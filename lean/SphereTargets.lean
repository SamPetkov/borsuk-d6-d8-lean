import Sphere
import Numbers

/-!
# Consequences for covers of the sphere

The existence of a suitable angular cover remains a hypothesis in each result.
-/

namespace BorsukCov

/-- A cover of the unit sphere in dimension 4 with the stated tolerance and
at most 10 cells gives a partition with at most 11 nonempty parts. -/
theorem sphere_target_5 {M : ℕ} {ν : ℝ} (hM : M ≤ 10) (hν : ν ≤ 12000 / 100000)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 4)))
    (hc : ∀ u, ‖u‖ = 1 → ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ‖u‖ = 1 → ∀ v ∈ C i, ‖v‖ = 1 → -ν ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 5))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 5))),
      P.card ≤ M + 1 ∧ M + 1 ≤ 11 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 5)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 5)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  obtain ⟨p, count, hcover, hdisj, hd⟩ :=
    sphere_partition_of_sweep (k := 4) sweep5 (by decide) hν C hc ha K hK hD
  exact ⟨p, count, Nat.succ_le_succ hM, hcover, hdisj, hd⟩

/-- A cover of the unit sphere in dimension 6 with the stated tolerance and
at most 43 cells gives a partition with at most 44 nonempty parts. -/
theorem sphere_target_7 {M : ℕ} {ν : ℝ} (hM : M ≤ 43) (hν : ν ≤ 7640 / 100000)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 6)))
    (hc : ∀ u, ‖u‖ = 1 → ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ‖u‖ = 1 → ∀ v ∈ C i, ‖v‖ = 1 → -ν ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 7))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 7))),
      P.card ≤ M + 1 ∧ M + 1 ≤ 44 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 7)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 7)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  obtain ⟨p, count, hcover, hdisj, hd⟩ :=
    sphere_partition_of_sweep (k := 6) sweep7 (by decide) hν C hc ha K hK hD
  exact ⟨p, count, Nat.succ_le_succ hM, hcover, hdisj, hd⟩

/-- A cover of the unit sphere in dimension 8 with the stated tolerance and
at most 155 cells gives a partition with at most 156 nonempty parts. -/
theorem sphere_target_9 {M : ℕ} {ν : ℝ} (hM : M ≤ 155) (hν : ν ≤ 5594 / 100000)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin 8)))
    (hc : ∀ u, ‖u‖ = 1 → ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ‖u‖ = 1 → ∀ v ∈ C i, ‖v‖ = 1 → -ν ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin 9))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 9))),
      P.card ≤ M + 1 ∧ M + 1 ≤ 156 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 9)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 9)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  obtain ⟨p, count, hcover, hdisj, hd⟩ :=
    sphere_partition_of_sweep (k := 8) sweep9 (by decide) hν C hc ha K hK hD
  exact ⟨p, count, Nat.succ_le_succ hM, hcover, hdisj, hd⟩

end BorsukCov
