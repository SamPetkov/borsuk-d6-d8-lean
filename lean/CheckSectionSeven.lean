import SectionSeven

open BorsukCov

#print axioms BorsukCov.sweep_margin_bounds
#print axioms BorsukCov.jung_bracket_5
#print axioms BorsukCov.certified_5_1
#print axioms BorsukCov.certified_5_2
#print axioms BorsukCov.certified_5_3
#print axioms BorsukCov.certified_5_4
#print axioms BorsukCov.certified_5_5
#print axioms BorsukCov.certified_5_6
#print axioms BorsukCov.certified_5_7
#print axioms BorsukCov.certified_5_8
#print axioms BorsukCov.certified_5_9
#print axioms BorsukCov.jung_bracket_6
#print axioms BorsukCov.certified_6_1
#print axioms BorsukCov.certified_6_2
#print axioms BorsukCov.certified_6_3
#print axioms BorsukCov.certified_6_4
#print axioms BorsukCov.certified_6_5
#print axioms BorsukCov.certified_6_6
#print axioms BorsukCov.certified_6_7
#print axioms BorsukCov.certified_6_8
#print axioms BorsukCov.certified_6_9
#print axioms BorsukCov.jung_bracket_7
#print axioms BorsukCov.certified_7_1
#print axioms BorsukCov.certified_7_2
#print axioms BorsukCov.certified_7_3
#print axioms BorsukCov.certified_7_4
#print axioms BorsukCov.certified_7_5
#print axioms BorsukCov.certified_7_6
#print axioms BorsukCov.certified_7_7
#print axioms BorsukCov.certified_7_8
#print axioms BorsukCov.jung_bracket_8
#print axioms BorsukCov.certified_8_1
#print axioms BorsukCov.certified_8_2
#print axioms BorsukCov.certified_8_3
#print axioms BorsukCov.certified_8_4
#print axioms BorsukCov.certified_8_5
#print axioms BorsukCov.certified_8_6
#print axioms BorsukCov.certified_8_7
#print axioms BorsukCov.certified_8_8
#print axioms BorsukCov.jung_bracket_9
#print axioms BorsukCov.certified_9_1
#print axioms BorsukCov.certified_9_2
#print axioms BorsukCov.certified_9_3
#print axioms BorsukCov.certified_9_4
#print axioms BorsukCov.certified_9_5
#print axioms BorsukCov.certified_9_6
#print axioms BorsukCov.certified_9_7
#print axioms BorsukCov.certified_9_8

#print axioms BorsukCov.regime_cap_diam_sq_le
#print axioms BorsukCov.sweep_unit_cover
#print axioms BorsukCov.sweep_cover
#print axioms BorsukCov.metric_sweep
#print axioms BorsukCov.partition_of_sweep
#print axioms BorsukCov.certified_angular_tolerances
#print axioms BorsukCov.sweep5
#print axioms BorsukCov.certified_partition_5
#print axioms BorsukCov.sweep6
#print axioms BorsukCov.certified_partition_6
#print axioms BorsukCov.sweep7
#print axioms BorsukCov.certified_partition_7
#print axioms BorsukCov.sweep8
#print axioms BorsukCov.certified_partition_8
#print axioms BorsukCov.sweep9
#print axioms BorsukCov.certified_partition_9

example {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 4))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(12000 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 5))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 5))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 5)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 5)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  certified_partition_5 C hc ha K hK hD

example {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 5))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(9339 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 6))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 6))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 6)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 6)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  certified_partition_6 C hc ha K hK hD

example {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 6))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(7640 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 7))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 7))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 7)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 7)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  certified_partition_7 C hc ha K hK hD

example {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 7))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(6465 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 8))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 8))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 8)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 8)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  certified_partition_8 C hc ha K hK hD

example {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 8))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(5594 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 9))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 9))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 9)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 9)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  certified_partition_9 C hc ha K hK hD
