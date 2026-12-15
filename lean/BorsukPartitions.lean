import BorsukCov
import PartitionMetric

/-!
# Quantitative Borsuk partitions in dimensions six and eight

These conclusions concern the nonempty parts of an exact partition. Each
hypothesis refers only to the initial set. The diameter need not be attained.
-/

namespace BorsukCov

/-- Any bounded set of positive diameter in dimension six admits a partition
into at most 27 nonempty parts with the stated quantitative contraction. -/
theorem borsuk_six_partition
    (K : Set (EuclideanSpace ℝ (Fin 6))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 6))),
      P.card ≤ 27 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 6)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 6)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ Real.sqrt (9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  metric_partition_of_cover K hK hD (borsuk_six hD)

/-- Any bounded set of positive diameter in dimension eight admits a partition
into at most 79 nonempty parts with the stated quantitative contraction. -/
theorem borsuk_eight_partition
    (K : Set (EuclideanSpace ℝ (Fin 8))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 8))),
      P.card ≤ 79 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 8)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 8)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ Real.sqrt (9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  metric_partition_of_cover K hK hD (borsuk_eight hD)

end BorsukCov
