# Queue-number lower bounds for bounded-treewidth graphs

[![Verification](https://github.com/m18964038698-glitch/queue-number-treewidth/actions/workflows/verify.yml/badge.svg)](https://github.com/m18964038698-glitch/queue-number-treewidth/actions/workflows/verify.yml)

AI-assisted research on ordinary queue layouts of finite simple graphs, with a
human-readable proof archive and a Lean 4 formalization.

## Main result

For every integer $k\ge 3$, there is a finite simple graph $G$ such that

$$\operatorname{tw}(G)\le k\quad\text{and}\quad\operatorname{qn}(G)\ge k+2.$$

Equivalently, if $Q(k)$ is the supremum of queue-numbers over finite graphs of
treewidth at most $k$, then $Q(k)\ge k+2$. In particular, there is a graph of
treewidth at most three requiring **at least five queues**. This is an existence
result; it is not a lower bound on every graph of treewidth $k$.

The final formal entry point is
[`FullQueue.treewidth_queue_lower_bound`](formal/FullQueue/MainLowerBound.lean):

```lean
theorem treewidth_queue_lower_bound (k : Nat) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      HasTreewidthAtMost G k ∧ ¬ HasQueueLayout G (k+1)
```

The definitions of [queue layouts](formal/FullQueue/Layout.lean) and
[tree decompositions](formal/FullQueue/TreeDecomposition.lean) are part of the
formal development. The final theorem has no seed, normalization, support,
track-layout, or reserve hypothesis left as an input.

## Read the proof

| Material | Location |
|---|---|
| Chinese main proof and finite witness recipe | [Main proof](paper/一般下界k加2_主证明.md) |
| Detailed intermediate arguments | [Derivations](docs/derivations/) |
| Dated internal reviews and scope of checking | [Reviews](docs/reviews/) |
| Earlier, sometimes refuted candidates | [Historical candidates](docs/historical-candidates/) |
| Complete Lean development | [formal/](formal/) |
| Archived local verification evidence | [evidence/original/](evidence/original/) |

The proof passes from arbitrary interleavings to homogeneous weighted templates,
reduces the relevant layers to unit-weight tracks, and uses a nine-neighbor
obstruction to obtain the treewidth-three witness. Finite copying and coning
then propagate the lower bound to all $k\ge3$.

**Formalization boundary.** The Lean construction uses a larger internal core,
batch expansions, and a more generous copy count than the compact paper
construction. It certifies the existence theorem above, not every exact vertex
count or tight parameter in the paper. The original local audit reports 117 own
Lean files and 2,060 kernel-safe declarations. Its allowed logical axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Historical logs are archived
evidence; the Actions badge shows the status of the public build.

## Reproduce

Install Git, Python 3, and [Elan](https://github.com/leanprover/elan). The project
pins Lean **4.19.0**, mathlib **v4.19.0** (commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`), and transitive dependencies.

```sh
cd formal
lake exe cache get
lake env python3 ../scripts/check_lean.py
```

On Windows, use `python` instead of `python3` if needed. The checker scans for
proof placeholders, orders the project's modules by their imports, recompiles
all own modules into a separate `checked/` directory with `--trust=0`, and runs
[`AxiomAudit.lean`](formal/AxiomAudit.lean). It never substitutes the archived
project `.olean` files for the published sources.

For a normal Lake build, `lake build` also builds the two libraries; run
`lake env lean --trust=0 AxiomAudit.lean` afterward for the explicit axiom audit.
mathlib and Lean binaries are fetched as dependencies rather than committed.

## References and status

- V. Wiechert, *On the queue-number of graphs with bounded tree-width*, The
  Electronic Journal of Combinatorics 24(1), P1.65 (2017),
  [arXiv:1608.06091](https://arxiv.org/abs/1608.06091).
- V. Dujmović, P. Morin, and D. R. Wood, *Layout of Graphs with Bounded Tree-Width*,
  SIAM Journal on Computing 34(3), 553–579 (2005),
  [arXiv:cs/0406024](https://arxiv.org/abs/cs/0406024).

This repository presents AI-assisted mathematical work for inspection and
reproduction. It does not claim journal acceptance, external peer review, or
worldwide priority. Please report mathematical or reproducibility issues through
GitHub Issues. If you find the project useful or interesting, a star is welcome.
