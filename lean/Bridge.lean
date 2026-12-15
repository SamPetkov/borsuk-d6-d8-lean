import Assembly
import Section7Metric

namespace BorsukCov

/-- Sufficient radius inequalities yield an exact partition for an arbitrary
horizontal cover satisfying the angular bound. -/
theorem partition_of_sweep {k M : ℕ} {μ : ℝ} (sweep : Sweep (k + 1) μ)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin k))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -μ * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin (k+1)))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin (k+1)))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin (k+1))))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin (k+1))))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  metric_sweep (μ := μ) (sweep_cover (M := M) sweep) C hc ha K hK hD

end BorsukCov
