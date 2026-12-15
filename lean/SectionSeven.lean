import Bridge
import Numbers

/-!
# Section 7. Certified sufficient tolerances in dimensions five through nine

The dimension is k+1. The hypotheses on the M horizontal sets are precisely that
they cover Euclidean k-space and that points of any one set meet the angular
bound. The proof works in particular for closed cones.
-/

namespace BorsukCov

/-- All five rows of the angular tolerance table. -/
theorem certified_angular_tolerances {k M : ℕ} {μ : ℝ}
    (row : (k = 4 ∧ μ = 12000 / 100000) ∨
           (k = 5 ∧ μ = 9339 / 100000) ∨
           (k = 6 ∧ μ = 7640 / 100000) ∨
           (k = 7 ∧ μ = 6465 / 100000) ∨
           (k = 8 ∧ μ = 5594 / 100000))
    (C : Fin M → Set (EuclideanSpace ℝ (Fin k))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -μ * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin (k+1)))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin (k+1)))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin (k+1))))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin (k+1))))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  refine partition_of_sweep ?_ C hc ha K hK hD
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sweep5
  · exact sweep6
  · exact sweep7
  · exact sweep8
  · exact sweep9

/-- Sufficient angular tolerance for dimension 5. -/
theorem certified_partition_5 {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 4))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(12000 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 5))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 5))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 5)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 5)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  partition_of_sweep (k := 4) (M := M) sweep5 C hc ha K hK hD

/-- Sufficient angular tolerance for dimension 6. -/
theorem certified_partition_6 {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 5))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(9339 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 6))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 6))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 6)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 6)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  partition_of_sweep (k := 5) (M := M) sweep6 C hc ha K hK hD

/-- Sufficient angular tolerance for dimension 7. -/
theorem certified_partition_7 {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 6))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(7640 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 7))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 7))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 7)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 7)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  partition_of_sweep (k := 6) (M := M) sweep7 C hc ha K hK hD

/-- Sufficient angular tolerance for dimension 8. -/
theorem certified_partition_8 {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 7))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(6465 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 8))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 8))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 8)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 8)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  partition_of_sweep (k := 7) (M := M) sweep8 C hc ha K hK hD

/-- Sufficient angular tolerance for dimension 9. -/
theorem certified_partition_9 {M : ℕ}
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 8))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -(5594 / 100000) * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 9))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 9))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 9)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 9)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  partition_of_sweep (k := 8) (M := M) sweep9 C hc ha K hK hD

end BorsukCov
