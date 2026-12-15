# Errata and deviations

**Reference** · Samuil Petkov, *Quantitative Borsuk Partitions in Dimensions Six and Eight via Contact-Point Covariance*, 14 December 2026.

**0 reported source errors · 1 generalization.** The [coordinate applications](../lean/CheckStatements.lean) and [Euclidean applications](../lean/CheckPartitions.lean) check the two forms of the main result. The latter include the union, the number of nonempty parts, disjointness and the bound on metric diameter. The square root converts the manuscript's squared-diameter factor into a diameter factor.

The [angular tolerance result](../lean/SectionSeven.lean) in Section 7 needs only coverage and the inner-product inequality. Dropping closedness and the cone property gives a slightly more general statement. It applies to all of the closed cones in the manuscript. The [42-interval arithmetic](../anc/certify_exact_b6_and_b8.py) was also checked separately in Python. These results do not establish that the proposed sphere covers in dimensions 5, 7 and 9 exist. Historical comparisons and optimality are outside the formal claims.
