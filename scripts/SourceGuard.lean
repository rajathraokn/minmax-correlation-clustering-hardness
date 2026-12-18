/-!
# Source guard

Run by `scripts/check.sh` before the build, on a copy of `scripts/`, as

    lean --run SourceGuard.lean FILE...

It fails if a file contains, outside comments, one of the words in `bannedWords`, a word that
starts with `builtin_`, a `#` command other than `#print` and `#check` (the vector literal `#v[`
is allowed), an attribute other than `@[simp]`, a string literal, a `«»`-quoted name, a comment
marker directly after a symbol (see below) or an unterminated block comment. This is a list of
known constructs, not a proof that no code runs while the modules are compiled or imported.
Attributes are allow-listed (only `@[simp]`) rather than banned one by one, because several of
them register code that a tactic runs later (for example `@[aesop safe]` on a tactic generator).
The banned words cover:

- axioms and `sorry`;
- declarations that the kernel does not check (`unsafe`, `partial`) or whose compiled code
  replaces them (`implemented_by`, `extern`);
- proofs by evaluation in the compiler (`native_decide`, `decide +native`, `Lean.ofReduceBool`);
- options such as `debug.skipKernelTC`;
- the commands and tactics that run code while a file is compiled (`run_cmd`, `run_elab`,
  `run_meta`, `run_tac`, `by_elab`, `#eval`, `#guard` and other `#` commands) or when it is
  imported (`initialize`, the attribute `init`);
- new syntax, which could change what the statements mean (`macro`, `elab`, `syntax`,
  notations, ...);
- the attributes that register code which Lean or a tactic runs later, possibly while another
  file is compiled: elaborators, macros, parsers, delaborators and unexpanders, simplification
  procedures (`simproc`, `dsimproc`), `norm_num` and `positivity` extensions, code actions,
  linters and widgets, and every `builtin_` attribute;
- the `attribute` command, which attaches attributes outside `@[...]`;
- the tactic frameworks Aesop and Plausible, which run code given to them as rules or as
  instances (`by aesop (add safe tactic t)` runs `t`, and `plausible` evaluates compiled
  instances);
- the namespaces `Lean`, `Lake`, `IO` and `System`, which hold Lean's metaprogramming API, Lake,
  and the functions that read and write files or start processes (so `open Lean` and
  `import Lean` fail too).

Words are maximal runs of ASCII letters, digits, `_`, `'`, `!` and `?`, close to Lean's
identifiers, so `axioms` or `partialSum` do not match, while the tactics `norm_num` and
`positivity` do; the parts of a dotted name are separate words, so `Lean.Elab` and `IO.FS` match.
Where Lean's tokenization of a run is unclear (a run that starts with a digit, `'`, `!` or `?`),
any banned word inside the run counts.

The guard does not parse Lean. It only separates comments from code, following Lean's rules: a
line comment runs from two dashes to the end of the line, and block comments, doc comments
included, nest. Outside comments, Lean reads two dashes, or a slash followed by a dash, as the
start of a comment, unless the marker is inside a string literal or a `«»`-quoted name, which are
rejected, or its first character belongs to a longer token that starts before it: two slashes
and a dash are the token `//` followed by a dash, and `<` with two dashes is the token `<-`
followed by a dash. So a comment marker must follow whitespace, an ASCII letter or digit, `_`, a
closing bracket or the end of a comment; after any other character it is rejected. With these
rules the separation agrees with Lean's.
-/

/-- Words that must not occur outside comments. -/
def bannedWords : List String := [
  -- axioms and placeholders
  "axiom", "sorry", "admit",
  -- declarations the kernel does not check, or whose compiled code replaces them
  "unsafe", "partial", "implemented_by", "extern",
  -- proofs by evaluation in the compiler (`decide +native`, `Lean.ofReduceBool`)
  "native_decide", "native", "ofReduceBool", "ofReduceNat", "trustCompiler",
  -- code run while the file is compiled, or when it is imported
  "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab", "initialize", "init",
  -- new syntax, which could change what the statements mean
  "macro", "macro_rules", "elab", "elab_rules", "syntax", "declare_syntax_cat",
  "notation", "infix", "infixl", "infixr", "prefix", "postfix", "binder_predicate",
  -- attributes that register code run later by Lean or by a tactic
  "command_elab", "term_elab", "tactic", "command_parser", "term_parser", "tactic_parser",
  "delab", "app_delab", "app_unexpander",
  "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "norm_num", "positivity",
  "code_action_provider", "command_code_action", "hole_code_action", "tactic_code_action",
  "env_linter", "widget_module", "server_rpc_method",
  -- attributes outside `@[...]`
  "attribute",
  -- tactic frameworks that run code given to them as rules or instances
  "aesop", "Aesop", "add_aesop_rules", "erase_aesop_rules", "declare_aesop_rule_sets",
  "plausible", "Plausible", "slim_check",
  -- metaprogramming, Lake, files and processes
  "Lean", "Lake", "IO", "System",
  -- options such as `set_option debug.skipKernelTC true`
  "debug"]

/-- Words that may follow `#` outside comments: the commands `#print` and `#check`, and the
vector literal `#v[`. -/
def allowedAfterHash : List String := ["print", "check", "v"]

/-- The only attribute list allowed outside comments: `@[` must be followed by exactly this. -/
def allowedAttribute : List Char := "simp]".toList

def isRunChar (c : Char) : Bool :=
  (c.val < 128 && c.isAlphanum) || c == '_' || c == '\'' || c == '!' || c == '?'

def isIdentStart (c : Char) : Bool :=
  (c.val < 128 && c.isAlpha) || c == '_'

/-- May a comment marker follow `c` (the previous character read as code, or a space after a
comment or at the start of the file)? After other characters Lean may read the marker's first
character as part of a longer token, such as `//` or `<-`. -/
def markerMayFollow (c : Char) : Bool :=
  c.isWhitespace || (c.val < 128 && c.isAlphanum) || c == '_' || c == ')' || c == ']' || c == '}'

/-- Does `w` occur in `s`? -/
def containsWord (s w : String) : Bool :=
  (s.splitOn w).length > 1

/-- The violations in one file, as (line, description). -/
def scan (src : Array Char) : Array (Nat × String) := Id.run do
  let n := src.size
  let at? (k : Nat) : Char := if k < n then src[k]! else ' '
  let mut i := 0
  let mut line := 1
  let mut depth := 0          -- nesting depth of block comments; 0 in code
  let mut inLineComment := false
  let mut commentStart := 0   -- line where the outermost block comment opened
  let mut prev := ' '         -- previous character read as code; a space after a comment
  let mut hits : Array (Nat × String) := #[]
  while i < n do
    let c := src[i]!
    if inLineComment then
      if c == '\n' then
        inLineComment := false
        prev := ' '
        line := line + 1
      i := i + 1
    else if depth > 0 then
      if c == '-' && at? (i+1) == '/' then
        depth := depth - 1
        if depth == 0 then prev := ' '
        i := i + 2
      else if c == '/' && at? (i+1) == '-' then
        depth := depth + 1
        i := i + 2
      else
        if c == '\n' then line := line + 1
        i := i + 1
    else if c == '-' && at? (i+1) == '-' then
      if !markerMayFollow prev then
        hits := hits.push (line, s!"'--' directly after '{prev}'")
      inLineComment := true
      i := i + 2
    else if c == '/' && at? (i+1) == '-' then
      if !markerMayFollow prev then
        hits := hits.push (line, s!"'/-' directly after '{prev}'")
      -- `/--` and `/-!` start doc comments, whose bodies Lean reads like other block comments
      depth := 1
      commentStart := line
      i := if at? (i+2) == '-' || at? (i+2) == '!' then i + 3 else i + 2
    else if c == '"' then
      hits := hits.push (line, "string literal")
      prev := c
      i := i + 1
    else if c == '«' then
      hits := hits.push (line, "«»-quoted name")
      prev := c
      i := i + 1
    else if c == '@' && at? (i+1) == '[' then
      -- only `@[simp]`; the rest of the list is then scanned like other code
      if (src.extract (i+2) (i+2+allowedAttribute.length)).toList != allowedAttribute then
        hits := hits.push (line, "attribute other than @[simp]")
      prev := '['
      i := i + 2
    else if isRunChar c then
      let start := i
      while i < n && isRunChar src[i]! do
        i := i + 1
      prev := src[i-1]!
      let w := String.ofList (src.extract start i).toList
      if isIdentStart c then
        if bannedWords.contains w || w.startsWith "builtin_" then
          hits := hits.push (line, s!"'{w}'")
        if start > 0 && src[start-1]! == '#' && !allowedAfterHash.contains w then
          hits := hits.push (line, s!"'#{w}'")
      else
        for b in bannedWords do
          if containsWord w b then
            hits := hits.push (line, s!"'{b}' inside '{w}'")
    else
      if c == '\n' then line := line + 1
      prev := c
      i := i + 1
  if depth > 0 then
    hits := hits.push (commentStart, "unterminated block comment")
  return hits

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lean --run scripts/SourceGuard.lean FILE..."
    return 2
  let mut bad := 0
  for file in args do
    let src ← IO.FS.readFile file
    for (line, what) in scan src.toList.toArray do
      IO.eprintln s!"{file}:{line}: {what}"
      bad := bad + 1
  if bad > 0 then
    IO.eprintln s!"Source guard: {bad} forbidden constructs in {args.length} files"
    return 1
  IO.println s!"Source guard: {args.length} files checked, no forbidden constructs"
  return 0
