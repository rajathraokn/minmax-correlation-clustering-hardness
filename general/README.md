# Nearly √(log n) hardness of approximation on general graphs

We formalize the general-graph lower bound for vertex-wise min-max correlation clustering in Lean 4. The bound is within a factor of $\sqrt{\log\log n}$ of $\sqrt{\log n}$.

The [promise theorem](MinMaxPromise.lean) proves NP-hardness of distinguishing optimum 1 from optimum greater than 1 and at least

$$c\sqrt{\frac{\log_2 n}{\log_2\log_2 n}}$$

for a fixed constant $c>0$. Both cases are simple unweighted 2-degenerate signed graphs. All negative edges form a single star. In the high-cost case the star has exactly as many edges as the optimum.

A clustering assigns each vertex a cluster label. A positive edge disagrees when its endpoints have different labels. A negative edge disagrees when their labels coincide. The load of a vertex is its number of disagreeing neighbors. The objective minimizes the maximum load. Unlisted pairs contribute nothing.

## Statements

The following declarations are in `General.Compressed`.

| Declaration | What Lean proves |
| --- | --- |
| [vertexOpt and exact_iff_vertexOpt](VertexObjective.lean) | The minimum achievable maximum load agrees with the formulation by forbidden families of distinct neighbors. |
| [minmax_reduction](MinMaxPromise.lean) | One polynomial-time map sends satisfiable and unsatisfiable encoded 3-SAT instances to the respective sides of the gap. The output order is at least the input encoding length. |
| [minmax_promise_npHard](MinMaxPromise.lean) | The gap is NP-hard in CSLib Frontier's promise-problem formulation. |
| [minmax_hardness](MinMax.lean) | Every language separating the two sides is NP-hard. |
| [minmax_approx_implies_P_eq_NP](MinMax.lean) | A deterministic polynomial-time natural-valued upper estimator with ratio $o(\sqrt{\log n / \log\log n})$ on all sufficiently large graphs of this form implies P = NP. |

The [encoding](TransferRoot.lean) pairs a unary count of additional isolated vertices with a signed edge list. The [order](Output.lean) counts these isolates and the distinct endpoints. The gap parameter is absent from the input. [minmaxGap](MinMaxPromise.lean) writes the bound as `targetRate n ≤ D * vertexOpt G` with $D=1/c$. The [rate](ApproxRoot.lean) uses real base-two logarithms. The approximation theorem concerns the reported value. It makes no claim about randomized algorithms.

## Proof map

1. [ScanProgram](ScanProgram.lean) and [PlaneSound](PlaneSound.lean) give the outer verifier and a uniform circuit for its checks. [DecodeRate](DecodeRate.lean) bounds the inner decoder's error with one common list across requests.
2. [BlockMachine](BlockMachine.lean) implements the query, read and acceptance operations. [BlockInstall](BlockInstall.lean) proves the projection guarantees. [GrowingHard](GrowingHard.lean) constructs the uniform single-copy source.
3. [SmallValue](SmallValue.lean) bounds repetition. [Uniform](Uniform.lean) constructs the graph in polynomial time. [RunRoot](RunRoot.lean) proves the gap and bounds the output order.
4. [MinMaxPromise](MinMaxPromise.lean) composes those results into the reduction. [MinMax](MinMax.lean) gives the consequence for approximation.

## Reproduce the check

Use Git, Bash, [elan](https://github.com/leanprover/elan) and `shasum`. From the repository root, use a fresh checkout of [CSLib Frontier at the pinned revision](https://github.com/cslib-community/cslib-frontier/tree/6fa12e2982992a98e498fef689b7612a2416ff01). The checker uses Lean 4.37.0.

```bash
git clone https://github.com/cslib-community/cslib-frontier.git ../cslib-frontier
git -C ../cslib-frontier checkout --detach 6fa12e2982992a98e498fef689b7612a2416ff01
(cd ../cslib-frontier && lake exe cache get)
bash general/root-check.sh ../cslib-frontier --full
```

The cache command fetches compiled dependencies. The full check rebuilds and replays all 343 local proof modules and can take several hours. For later incremental checks, omit `--full`. The top-level Lake targets and `scripts/check.sh` cover the separate complete-graph result.

[CheckRoot](CheckRoot.lean) checks 1,075 declarations against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`, and runs 217 guard examples. [ReplayRoot](ReplayRoot.lean) invokes LeanChecker on local modules. Upstream imports are trusted. The [archived development log](promise-verification.txt) records an incremental run, including the final promise module and SHA-256 digests of every Lean input and the check script. Earlier incremental logs and build artifacts are omitted. To compare the source files with the recorded digests, run this from the repository root.

```bash
awk '/^[0-9a-f]+  general\// && length($1) == 64' general/promise-verification.txt | shasum -a 256 -c -
```

The formalization was developed with AI assistance, including Codex and Claude Code. The kernel checks establish the formal statements. Independent review of the mathematical interpretation is welcome.
