import BorsukCov

example {D : ℝ} (hd : 0 < D) (K : Set (Fin 6 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∑ i, (x i - y i)^2 ≤ D^2) :
    ∃ c : Fin 27 → Set (Fin 6 → ℝ),
      (∀ x ∈ K, ∃ i, x ∈ c i) ∧
      (∀ i, ∀ x ∈ c i, ∀ y ∈ c i, ∑ j, (x j - y j)^2 ≤ (9999 / 10000 : ℝ) * D^2) :=
  BorsukCov.borsuk_six hd K hK


example {D : ℝ} (hd : 0 < D) (K : Set (Fin 8 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∑ i, (x i - y i)^2 ≤ D^2) :
    ∃ c : Fin 79 → Set (Fin 8 → ℝ),
      (∀ x ∈ K, ∃ i, x ∈ c i) ∧
      (∀ i, ∀ x ∈ c i, ∀ y ∈ c i, ∑ j, (x j - y j)^2 ≤ (9999 / 10000 : ℝ) * D^2) :=
  BorsukCov.borsuk_eight hd K hK
