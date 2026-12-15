# Quantitative Borsuk partitions in dimensions six and eight

**Samuil Petkov** · École normale supérieure, Université PSL

How many smaller pieces suffice to partition a bounded set? In dimension six the proof gives **at most 27**, and in dimension eight it gives **at most 79**. For a bounded set in real Euclidean space with diameter $D>0$, each nonempty part has diameter at most $\sqrt{9999/10000}\,D$. The parts are pairwise disjoint and their union is the given set. The diameter need not be attained.

[Read the partition theorems](lean/BorsukPartitions.lean) · [Check their types](lean/CheckPartitions.lean) · [Exact arithmetic](anc/certify_exact_b6_and_b8.py)

<!-- mathematical-illustration -->
## Can we keep the top in one piece even when the disk is too wide?

Start with an equilateral triangle of side one. Which points can we add without increasing its diameter? Every new point must lie within one unit of **each** corner. Lower the cut and watch the width of the enclosing disk pass one while the curved triangle inside it stays narrower at the cut.

In dimensions six and eight, keeping the top in one piece requires controlling distances between points at different heights too. The proof uses the positions and weights of the points touching the enclosing ball to do this. It gives at most 27 and 79 parts respectively, each with squared diameter at most $9999/10000$ of the original squared diameter. [NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) reports smaller counts with a different construction.

![A moving chord crosses a disk and a Reuleaux triangle, with bars comparing their widths to one unit.](docs/intuition/motion.gif)

The bars give the widths of planar slices, illustrating why a bound on the whole disk can miss the effect of the contacts. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## How the count arises

The construction splits a translated lens into an upper cap and a lower layer. Near the limiting circumradius, the contact points of a minimal enclosing ball constrain the cap through a [covariance estimate](lean/BorsukCov/CovarianceLemma.lean). The cap fits in one piece. The [lower layer](lean/BorsukCov/LowerLayer.lean) and [cone estimates](lean/BorsukCov/Cones.lean) supply 26 or 78 more.

The [coordinate theorems](lean/BorsukCov/JungContact.lean) give covers. The [metric argument](lean/PartitionMetric.lean) takes the first covering set containing each point, removes empty parts and bounds the diameter by taking a supremum. The final statements are **BorsukCov.borsuk_six_partition** and **BorsukCov.borsuk_eight_partition**.

The manuscript is *Quantitative Borsuk Partitions in Dimensions Six and Eight via Contact-Point Covariance*. The [two-contact construction of NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) reports smaller counts of 19 and 47. Our one-cap construction specifies the contraction explicitly. The factor 9999/10000 applies to squared diameter.

## The 42 radius intervals

[The proof of Section 7](lean/SectionSeven.lean) treats dimensions 5 through 9. A cover of the horizontal space by $M$ cells meeting the specified inner-product bound gives at most $M+1$ nonempty parts, with squared diameters at most $(1-10^{-6})D^2$. The [sphere version](lean/SphereTargets.lean) extends the cells of a spherical cover along rays. The numbers 11, 44 and 156 in dimensions 5, 7 and 9 are **conditional on the required covers**.

The [endpoint estimate](lean/Endpoint.lean), [partition construction](lean/Assembly.lean) and [rational comparisons](lean/Numbers.lean) are checked in Lean. The [optional generator](lean/generate_numbers.py) writes the six files Numbers.lean and Numbers5.lean through Numbers9.lean. Copy the generator to an empty directory and run that copy to compare the six outputs with the checked sources. It is not part of the proof. [Source digests and 68 axiom reports](checks/section7-4.33.1.txt) cover this extension.

## Reproduce the checks

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run these commands from the repository root. The Python check uses the standard library. The first Lake run downloads dependencies.

~~~sh
python -B -O anc/certify_exact_b6_and_b8.py
cd lean
lake exe cache get
lake build BorsukCov
lake env bash -e -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j2 -DwarningAsError=true CheckStatements.lean
  lean -j2 -DwarningAsError=true -o PartitionMetric.olean PartitionMetric.lean
  lean -j2 -DwarningAsError=true -o BorsukPartitions.olean BorsukPartitions.lean
  lean -j2 -DwarningAsError=true CheckPartitions.lean
  for m in Regime Endpoint Assembly Section7Metric Bridge NumbersData Numbers5 Numbers6 Numbers7 Numbers8 Numbers9 Numbers SectionSeven Sphere SphereTargets; do
    lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  lean -j2 -DwarningAsError=true CheckSectionSeven.lean
  lean -j2 -DwarningAsError=true CheckSphereTargets.lean
'
~~~

The [toolchain](lean/lean-toolchain) pins Lean **4.33.1** and the [manifest](lean/lake-manifest.json) pins [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Compare the [source hashes and 6 axiom reports](checks/lean-4.33.1.txt) and [arithmetic output](checks/arithmetic.txt). The [partition replay](checks/partitions-4.33.1.txt) adds the two metric theorems and their auxiliary lemmas. All reported dependencies are drawn from `propext`, `Classical.choice` and `Quot.sound`. The [historical package](repro_bundle/) preserves the Lean 4.32.0 sources, pin checks and version changes. Use the extracted `lean/` directory above for the current replay.

## Errata and deviations

[The coverage record](docs/ERRATA-AND-DEVIATIONS.md) records one generalization and zero reported source errors. The exact Python check is independent of the Lean proof.

## Citation and reuse

Cite Samuil Petkov, the manuscript named above and the commit used for a reproduction. This is a standalone snapshot of an AI-assisted project. Lean and Mathlib retain their own licenses. No separate license is granted here for the original materials.
