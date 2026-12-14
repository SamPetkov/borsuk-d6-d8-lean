# Covering sets of smaller diameter in dimensions six and eight

**Samuil Petkov** · École normale supérieure, Université PSL

How many smaller pieces suffice to partition a bounded set? In dimension six the proof gives **27**, and in dimension eight it gives **79**. For an arbitrary real coordinate set of diameter at most $D$, with $D>0$, any two points in the same piece have squared distance at most $(9999/10000)D^2$. No finiteness or closure assumption is needed.

[Read the exported theorems](lean/BorsukCov/JungContact.lean) · [Check their types](lean/CheckStatements.lean) · [Exact arithmetic](anc/certify_exact_b6_and_b8.py)

## How the count arises

The construction splits a translated lens into an upper cap and a lower layer. Near the limiting circumradius, the contact points of a minimal enclosing ball constrain the cap through a [covariance estimate](lean/BorsukCov/CovarianceLemma.lean). The cap fits in one piece. The [lower layer](lean/BorsukCov/LowerLayer.lean) and [cone estimates](lean/BorsukCov/Cones.lean) supply 26 or 78 more.

The Lean statements `BorsukCov.borsuk_six` and `BorsukCov.borsuk_eight` give covers. Number the sets and assign each point to the first set containing it. Deleting empty parts now gives a partition with the same diameter bound, because each part is contained in a covering set.

The accompanying manuscript is *Improved Upper Bounds for Borsuk Numbers in Dimensions Six and Eight via Contact-Point Covariance*. The separate Section 7 check treats 42 radius intervals. The numbers above are upper bounds. The argument does not assert optimality.

## Reproduce the checks

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run these commands from the repository root. The Python check uses the standard library. The first Lake run downloads dependencies.

~~~sh
python -B -O anc/certify_exact_b6_and_b8.py
cd lean
lake exe cache get
lake build BorsukCov
lake env lean -DwarningAsError=true CheckStatements.lean
~~~

The [manifest](lean/lake-manifest.json) pins Lean **4.33.1** with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Compare the [source hashes and 6 axiom reports](checks/lean-4.33.1.txt) and [arithmetic output](checks/arithmetic.txt). All 6 probes report only `propext`, `Classical.choice` and `Quot.sound`. The [historical package](repro_bundle/) preserves the Lean 4.32.0 sources, pin checks and version changes. Use the extracted `lean/` directory above for the current replay.

## Errata and deviations

[The coverage record](docs/ERRATA-AND-DEVIATIONS.md) lists two differences in formulation or scope and zero reported source errors.

## Citation and reuse

Cite Samuil Petkov, the manuscript named above and the commit used for a reproduction. This is a standalone snapshot of an AI-assisted project. Lean and Mathlib retain their own licenses. No separate license is granted here for the original materials.
