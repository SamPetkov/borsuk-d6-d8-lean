import BorsukPartitions

#print axioms BorsukCov.borsuk_six
#print axioms BorsukCov.borsuk_eight
#print axioms BorsukCov.contraction_lt
#print axioms BorsukCov.metric_partition_of_cover
#print axioms BorsukCov.borsuk_six_partition
#print axioms BorsukCov.borsuk_eight_partition

example (K : Set (EuclideanSpace ℝ (Fin 6)))
    (h : Bornology.IsBounded K) (hpos : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 6))),
      P.card ≤ 27 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 6)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 6)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ √(9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  BorsukCov.borsuk_six_partition K h hpos

example (K : Set (EuclideanSpace ℝ (Fin 8)))
    (h : Bornology.IsBounded K) (hpos : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 8))),
      P.card ≤ 79 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 8)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 8)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ √(9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  BorsukCov.borsuk_eight_partition K h hpos
