#!/usr/bin/env bash
# Build the release and check it.
#
# Usage: scripts/check.sh [--fresh]
#
# Steps (the script stops at the first failure and names the step):
#  1. repository: there is no lakefile.lean (Lake would use it instead of lakefile.toml), and
#     lakefile.toml, lake-manifest.json and lean-toolchain have the SHA-256 digests written below.
#     In a git checkout, the working tree must equal the commit (`git status --porcelain
#     --untracked-files=all` prints nothing, no file is marked assume-unchanged or
#     skip-worktree, and the only file or folder that .gitignore or another exclude file hides
#     is .lake/); outside one the script warns and goes on. Every tracked file (outside a
#     git checkout: every file outside .lake/) must be one of the sources, scripts, configuration
#     files and documents of the release (allowed_files below), so a copy cannot ship build
#     outputs. The script records HEAD and the SHA-256 of these files, and copies the files of
#     scripts/ that it uses to a new temporary folder; every later step runs them from there.
#     After the build and before every later step, HEAD, the files and the copy must be
#     unchanged. This detects changes that are still present when the script looks. It cannot
#     detect changes that code run by the build makes and undoes in between, nor changes to the
#     build outputs, the toolchain or the dependencies (README.md, Threat model).
#  2. toolchain: Lean and Lake report version 4.37.0 (Lean commit 8ace68f); lean, leanchecker,
#     leanexport and nanoda_bin are called from the toolchain directory that
#     `lean --print-prefix` reports, not looked up on the PATH.
#  3. source guard (SourceGuard.lean): every file in Astra/ and frontier/ is a .lean file whose
#     name has only ASCII letters, digits and _ (so a file ending in .LEAN, which a
#     case-insensitive file system would compile without the guard reading it, fails), and
#     Astra.lean, Astra/ and frontier/ contain, outside comments, none of a list of known
#     constructs: axiom, sorry, unsafe, partial, implemented_by, extern, native_decide, commands
#     and attributes that run code (run_cmd, run_tac, #eval, initialize, elaborators, simprocs,
#     ...), any attribute other than @[simp], the attribute command, Aesop and Plausible, syntax
#     extensions, debug options, the namespaces Lean, Lake, IO and System, string literals,
#     «»-quoted names, and comment markers directly after a symbol (Lean reads //- as the token
#     // followed by a dash, not as a comment).
#  4. dependencies: Mathlib's compiled files are present (run `lake exe cache get` first; see
#     README.md, Building, if it fails).
#  5. build: delete .lake/build, so that every module of this repository is compiled from its
#     source, then `lake --wfail build`; then the modules built in .lake/build are exactly the
#     modules of the source files of step 3.
#  6. Examples.lean: small instances, checked by proof and by #guard.
#  7. Audit.lean: every declaration of the 24 modules (selected by module, not by name);
#     no axiom is declared there, and the dependency closure of those that are neither unsafe
#     nor partial (all but six that Lean generates for compiled code) uses only propext,
#     Classical.choice and Quot.sound and no unsafe or partial constant. The modules that no
#     other module imports must be Astra and Hardness.
#  8. Verify.lean: the three main theorems are theorems; their dependency closure has no
#     unsafe or partial constant and uses only the three axioms; their statements match the ones
#     written out in Verify.lean.
#     For 7 and 8 the script requires the lines these files print when they finish. Code in the
#     checked modules that ran during these steps could print such lines; step 3 is meant to
#     exclude such code, and step 9 does not depend on these lines.
#  9. independent kernel: leanexport writes the three main theorems and everything they depend on
#     to .lake/nanoda-export.ndjson; nanoda, a type checker written independently of Lean,
#     checks every declaration in it (16424), allowing only propext, Classical.choice and
#     Quot.sound, and prints the three statements with all implicit arguments and instances.
#     They must equal statements.expected, as the script read it in step 1.
# 10. leanchecker: Lean's kernel replays every module of step 5, each on top of its imports.
#
# --fresh: also run `leanchecker --fresh` on each module that no other module of this
# repository imports (Astra and Hardness, as step 7 requires). It replays, from an empty environment, every
# declaration these modules import or declare, Mathlib's and CSLib's included.
#
# These checks detect mistakes, accidental changes and the tampering patterns described in
# README.md. Building runs the code of this repository and of its dependencies, so they cannot
# defend against a deliberately hostile copy (see README.md, Threat model).
set -euo pipefail

# The braces make bash read the whole script before running it, so that editing the file while
# it runs cannot change what runs.
{
usage() { echo "Usage: scripts/check.sh [--fresh]" >&2; exit 2; }
fresh=false
if (( $# > 1 )); then usage; fi
case "${1:-}" in
  "") ;;
  --fresh) fresh=true ;;
  *) usage ;;
esac

cd "$(dirname "$0")/.."
root=$(pwd -P)

expected_version="4.37.0"
expected_commit="8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
main_theorems=(Astra.Frontier.gap_hard Astra.Frontier.complete_minmax_npHard
               Astra.Frontier.approx_implies_P_eq_NP)
axioms_line='axioms \[propext, Classical\.choice, Quot\.sound\]'
nanoda_declarations=16424
# The build configuration of the release.
config_digests="5996ae402357a6fcb9edfcea74dff5024da767380e77d80defa872203ba00c25  lakefile.toml
cfb4a8d1d6cd2f5ce81e7b7c589e8007f96d31b7c277a1e782fc0b1f66abadae  lake-manifest.json
32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e  lean-toolchain"
# The files of scripts/ that the steps use; they are run from a copy.
script_files=(SourceGuard.lean Examples.lean Audit.lean Verify.lean nanoda.json statements.expected)
# The files the release may contain outside .lake/: in a git checkout, the tracked files.
allowed_files='^(\.gitignore|LICENSE|README\.md|PROVENANCE\.json|lakefile\.toml|lake-manifest\.json|lean-toolchain|Astra\.lean|Astra/[A-Za-z0-9_]+\.lean|frontier/[A-Za-z0-9_]+\.lean|scripts/(check\.sh|SourceGuard\.lean|Examples\.lean|Audit\.lean|Verify\.lean|nanoda\.json|statements\.expected)|general/([A-Za-z0-9_]+\.lean|README\.md|promise-verification\.txt|root-check\.sh))$'

current_step="setup"
step_start=$SECONDS
timings=""
work=""
watching=false
fail() { echo "check.sh: $*" >&2; exit 1; }
# extra_ignored: files and folders that .gitignore or another exclude file hides from git status,
# other than .lake/.
extra_ignored() {
  git ls-files -z --others --ignored --exclude-standard --directory | tr '\0' '\n' |
    grep -vx '\.lake/' || true
}
on_exit() {
  local rc=$?
  if [[ -n "$work" ]]; then rm -rf "$work"; fi
  if (( rc != 0 )); then echo "check.sh: FAILED at step: $current_step" >&2; fi
}
trap on_exit EXIT
step() {
  # From the build on, every step first checks that nothing has changed (see verify_state).
  if $watching; then verify_state; fi
  timings+="  $current_step: $((SECONDS - step_start)) s"$'\n'
  current_step="$1"; step_start=$SECONDS
  printf '\n== %s\n' "$1"
}

# require FILE REGEX: FILE has a line matching the extended regular expression REGEX.
require() {
  grep -Eq "$2" "$1" || fail "missing expected output line /$2/ in $1"
}

if command -v shasum > /dev/null; then sha=(shasum -a 256); else sha=(sha256sum); fi

# list_files: every tracked file (outside a git checkout: every file outside .lake/), separated
# by NUL characters.
list_files() {
  if $git_checkout; then git ls-files -z
  else find . -path ./.lake -prune -o ! -type d -print0 | LC_ALL=C sort -z; fi
}

# snapshot: the SHA-256 of the files of list_files, computed here rather than taken from git.
# Each must be a regular file.
snapshot() {
  local f files=()
  while IFS= read -r -d '' f; do
    f=${f#./}
    [[ -f "$f" && ! -L "$f" ]] || fail "$f is not a regular file"
    files+=("$f")
  done < <(list_files)
  "${sha[@]}" "${files[@]}"
}

# verify_state: nothing has changed since step 1.
verify_state() {
  [[ ! -e lakefile.lean ]] || fail "a lakefile.lean appeared during the run"
  if $git_checkout; then
    [[ "$(git rev-parse HEAD)" == "$head" ]] || fail "HEAD changed during the run"
    local status
    status=$(git status --porcelain --untracked-files=all)
    [[ -z "$status" ]] || { echo "$status" >&2; fail "the working tree changed during the run (lines above)"; }
    status=$(extra_ignored)
    [[ -z "$status" ]] || { echo "$status" >&2; fail "ignored files appeared outside .lake/ during the run (lines above)"; }
  fi
  [[ "$(snapshot)" == "$tree_digests" ]] || fail "files of the repository changed during the run"
  [[ "$(cd "$work" && "${sha[@]}" "${script_files[@]}")" == "$work_digests" ]] ||
    fail "the copy of scripts/ in $work changed during the run"
}

# 1. Repository --------------------------------------------------------------------------------
step "repository"
[[ ! -e lakefile.lean ]] ||
  fail "lakefile.lean exists; Lake would use it instead of lakefile.toml. Remove it."
if [[ -e .git ]]; then
  git_checkout=true
  command -v git > /dev/null || fail "this is a git checkout, but git is not installed"
  [[ "$(git rev-parse --show-toplevel)" == "$root" ]] ||
    fail "git reports a different top-level folder than $root"
  status=$(git status --porcelain --untracked-files=all)
  if [[ -n "$status" ]]; then
    echo "$status" >&2
    fail "the working tree differs from the commit (lines above). Commit or remove the" \
         "changes, or run the script in a fresh clone."
  fi
  ignored=$(extra_ignored)
  if [[ -n "$ignored" ]]; then
    echo "$ignored" >&2
    fail "ignored files or folders other than .lake/ (lines above). Remove them, or run the" \
         "script in a fresh clone."
  fi
  flagged=$(git ls-files -v | grep -E '^([a-z]|S) ' || true)
  if [[ -n "$flagged" ]]; then
    echo "$flagged" >&2
    fail "files marked assume-unchanged or skip-worktree (lines above)"
  fi
  head=$(git rev-parse HEAD)
  echo "Git checkout at commit $head; the working tree equals the commit (.lake/ aside)"
  echo "Compare this commit with the one you meant to check, for example the commit shown on GitHub."
else
  git_checkout=false
  echo "WARNING: $root is not a git checkout (there is no .git here), so this script cannot" \
       "confirm that the files are those of a published commit. It goes on, checks the" \
       "configuration digests and the list of allowed files, and checks that the files do not" \
       "change during the run." >&2
fi
[[ "$("${sha[@]}" lakefile.toml lake-manifest.json lean-toolchain)" == "$config_digests" ]] ||
  fail "lakefile.toml, lake-manifest.json or lean-toolchain differs from the release"
echo "lakefile.toml, lake-manifest.json and lean-toolchain are those of the release"
unexpected=""
while IFS= read -r -d '' f; do
  f=${f#./}
  [[ "$f" =~ $allowed_files ]] || unexpected+="$f"$'\n'
done < <(list_files)
if [[ -n "$unexpected" ]]; then
  printf '%s' "$unexpected" >&2
  fail "files that are not part of the release (lines above). The release contains only its" \
       "sources, scripts, configuration files and documents, never build outputs."
fi
echo "Every file is a source, script, configuration file or document of the release"
tree_digests=$(snapshot)
work=$(mktemp -d "${TMPDIR:-/tmp}/check-hardness.XXXXXX")
for f in "${script_files[@]}"; do
  [[ -f "scripts/$f" && ! -L "scripts/$f" ]] || fail "scripts/$f is not a regular file"
  cp "scripts/$f" "$work/$f"
done
work_digests=$(cd "$work" && "${sha[@]}" "${script_files[@]}")
[[ "$work_digests" == "$(cd scripts && "${sha[@]}" "${script_files[@]}")" ]] ||
  fail "the copy of scripts/ differs from scripts/"
expected_statements=$(< "$work/statements.expected")
echo "SHA-256 of $(wc -l <<< "$tree_digests" | tr -d ' ') files recorded; scripts copied to $work"

# 2. Toolchain ---------------------------------------------------------------------------------
step "toolchain"
sysroot=$(lean --print-prefix)
bin="$sysroot/bin"
for tool in lean lake leanchecker leanexport nanoda_bin; do
  [[ -x "$bin/$tool" ]] || fail "$bin/$tool not found"
done
lean_version=$("$bin/lean" --version)
lake_version=$(lake --version)
echo "$lean_version"
echo "$lake_version"
[[ "$lean_version" == *"version $expected_version,"* &&
   "$lean_version" == *"commit $expected_commit,"* ]] ||
  fail "expected Lean $expected_version, commit $expected_commit"
[[ "$lake_version" == *"(Lean version $expected_version)"* ]] ||
  fail "expected the Lake of Lean $expected_version"
echo "Tools from $bin"

# 3. Source guard ------------------------------------------------------------------------------
step "source guard"
# Every file in Astra/ and frontier/, not only those ending in .lean: on a case-insensitive file
# system Lake would also compile Astra/X.LEAN as the module Astra.X.
sources=(Astra.lean)
while IFS= read -r -d '' f; do sources+=("$f"); done < <(find Astra frontier ! -type d -print0 | LC_ALL=C sort -z)
modules=()
for f in "${sources[@]}"; do
  [[ -f "$f" && ! -L "$f" ]] || fail "$f is not a regular file"
  [[ "$f" =~ ^[A-Za-z0-9_/]+\.lean$ ]] ||
    fail "unexpected file $f: Astra/ and frontier/ may contain only .lean files whose names" \
         "have ASCII letters, digits and _"
  m=${f%.lean}; m=${m#frontier/}; modules+=("${m//\//.}")
done
expected_modules=$(printf '%s\n' "${modules[@]}" | LC_ALL=C sort)
"$bin/lean" --run "$work/SourceGuard.lean" "${sources[@]}"

# 4. Dependencies ------------------------------------------------------------------------------
step "dependencies"
[[ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Finset/Card.olean ]] ||
  fail "Mathlib's compiled files are missing. Run 'lake exe cache get' first (see README.md," \
       "Building, if it fails)."
echo "Mathlib's compiled files are present"

# 5. Build -------------------------------------------------------------------------------------
step "build"
# Build outputs are never reused: Lake would skip a module whose stored trace matches its source.
for d in .lake .lake/build; do
  [[ ! -L "$d" ]] || fail "$d is a symbolic link"
done
rm -rf .lake/build
echo "Removed .lake/build, so that Lake compiles every module of this repository from its source"
lake --wfail build
verify_state
watching=true
unchanged="the recorded files and the copy of scripts/"
if $git_checkout; then unchanged="the commit, the working tree, $unchanged"; fi
echo "Unchanged after the build: $unchanged"
built_modules=$(cd .lake/build/lib/lean && find . -name '*.olean' |
  sed -e 's|^\./||' -e 's|\.olean$||' -e 's|/|.|g' | LC_ALL=C sort)
if [[ "$built_modules" != "$expected_modules" ]]; then
  diff <(echo "$expected_modules") <(echo "$built_modules") >&2 || true
  fail "the modules in .lake/build/lib/lean (right) differ from the source files (left)"
fi
echo "Built modules: ${#modules[@]}, one for each source file"

# 6. Examples ----------------------------------------------------------------------------------
step "scripts/Examples.lean"
lake env "$bin/lean" -DwarningAsError=true "$work/Examples.lean"

# 7. Audit -------------------------------------------------------------------------------------
step "scripts/Audit.lean"
lake env "$bin/lean" -DwarningAsError=true "$work/Audit.lean" | tee .lake/check-audit.log
audit_modules=$(sed -n 's/^Audit: modules: //p' .lake/check-audit.log | tr ' ' '\n')
[[ "$audit_modules" == "$expected_modules" ]] ||
  fail "Audit did not cover exactly the modules of the source files"
require .lake/check-audit.log '^Audit: [0-9]+ declarations in [0-9]+ modules, [0-9]+ of them theorems, none an axiom$'
require .lake/check-audit.log "^Audit: [0-9]+ constants in the dependency closure of the [0-9]+ declarations that are neither unsafe nor partial, none unsafe or partial; $axioms_line\$"
tops=$(sed -n 's/^Audit: top modules: //p' .lake/check-audit.log)
[[ "$tops" == "Astra Hardness" ]] ||
  fail "Audit reported the top modules '$tops', not 'Astra Hardness'"

# 8. Verify ------------------------------------------------------------------------------------
step "scripts/Verify.lean"
lake env "$bin/lean" -DwarningAsError=true "$work/Verify.lean" | tee .lake/check-verify.log
for t in "${main_theorems[@]}"; do
  require .lake/check-verify.log "^Verify: theorem ${t//./\\.}: [0-9]+ constants in its dependency closure, none unsafe or partial; $axioms_line\$"
done
require .lake/check-verify.log "^Verify: the three main theorems: [0-9]+ constants in their dependency closure, none unsafe or partial; $axioms_line\$"
for t in Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard Cslib.Complexity.ThreeSAT_npHard \
         Cslib.Complexity.ThreeExactCoverRegular.computableInPolyTime_reduce3Reg \
         Astra.Frontier.fromCNF_poly Astra.Frontier.fromCNF_gap; do
  require .lake/check-verify.log "^Verify: theorem ${t//./\\.} is in the closure of the main theorems\$"
done
require .lake/check-verify.log '^Verify: the three statements match the ones written out in scripts/Verify\.lean$'

# 9. Independent kernel (nanoda) ---------------------------------------------------------------
step "independent kernel (leanexport and nanoda)"
rm -f .lake/nanoda-export.ndjson .lake/nanoda.out .lake/nanoda-statements.txt
LEAN_ABORT_ON_PANIC=1 lake env "$bin/leanexport" Hardness -- "${main_theorems[@]}" \
  > .lake/nanoda-export.ndjson
head -n 1 .lake/nanoda-export.ndjson | grep -q "\"githash\":\"$expected_commit\"" ||
  fail "the export was not written by Lean $expected_version"
"$bin/nanoda_bin" "$work/nanoda.json" > .lake/nanoda.out ||
  { cat .lake/nanoda.out; fail "nanoda rejected the export"; }
nanoda_result=$(tail -n 1 .lake/nanoda.out)
[[ "$nanoda_result" == "Checked $nanoda_declarations declarations with no errors" ]] ||
  fail "nanoda did not report 'Checked $nanoda_declarations declarations with no errors'" \
       "(last line: $nanoda_result)"
# The printed declarations: all lines but the last, without trailing blank lines.
sed '$d' .lake/nanoda.out | awk 'NF { while (n > 0) { print ""; n-- } print; next } { n++ }' \
  > .lake/nanoda-statements.txt
for t in "${main_theorems[@]}"; do
  grep -Eq "^theorem ${t//./\\.} " .lake/nanoda-statements.txt ||
    fail "$t is not a theorem in the export"
done
diff -u <(printf '%s\n' "$expected_statements") .lake/nanoda-statements.txt ||
  fail "the statements nanoda printed differ from scripts/statements.expected"
cat .lake/nanoda-statements.txt
echo "$nanoda_result"
echo "The statements equal scripts/statements.expected"

# 10. leanchecker ------------------------------------------------------------------------------
step "leanchecker (this repository's modules)"
lake env "$bin/leanchecker" --verbose "${modules[@]}" | tee .lake/check-leanchecker.log
replayed=$(sed -n 's/^replaying //p' .lake/check-leanchecker.log | LC_ALL=C sort)
[[ "$replayed" == "$expected_modules" ]] ||
  fail "leanchecker did not replay exactly the modules of the source files"

if $fresh; then
  for top in $tops; do
    step "leanchecker --fresh $top"
    lake env "$bin/leanchecker" --verbose --fresh "$top"
  done
fi

step "done"
echo "Unchanged at the end: $unchanged"
echo "Time per step:"
printf '%s' "$timings" | sed 1d
echo "All checks passed."
exit 0
}
