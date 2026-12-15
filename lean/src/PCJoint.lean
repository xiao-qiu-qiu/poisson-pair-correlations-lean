import PCBox
import PCMetric
import PCJordan
import PCLog

/-! The same exceptional set works for every bounded Jordan window. -/

open MeasureTheory Filter

namespace PPC

theorem poisson_of_probability {d : ℕ} (a : ℕ → Fin d → ℤ) (b : ℕ → Torus d)
    (γ : Torus d) {θ : Fin d → ℝ} (hθ : Scaling θ)
    (hp : ∀ l u : Fin d → ℚ, (∀ i, l i < u i) → ∀ ε : ℝ, 0 < ε →
      ∃ t K : ℝ, 1 < t ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
        volume.real {α | ε ≤ |samples (liftDiff (points a b α) γ) θ (qbox l u) N -
          boxVol l u|} ≤ K / (Real.log N)^t) :
    ∀ᵐ α : Torus d, Poisson (points a b α) γ θ := by
  filter_upwards [ae_samples_tendsto (fun α => liftDiff (points a b α) γ) hθ hp]
    with α hα
  intro B hB hfr
  exact (samples_tendsto_of_qbox hα hB hfr).congr'
    (pairCount_eventuallyEq_samples _ _ hθ hB).symm

/-- Joint additive energy alone suffices, for every fixed phase sequence,
offset and admissible scaling vector. -/
theorem joint_poisson {d : ℕ} (hd : 2 ≤ d) {a : ℕ → Fin d → ℤ} (ha : CoordInj a)
    {C : ℝ} (hC : 1 < C) (he : EnergyBound a C)
    (b : ℕ → Torus d) (γ : Torus d) {θ : Fin d → ℝ} (hθ : Scaling θ) :
    ∀ᵐ α : Torus d, Poisson (points a b α) γ θ :=
  poisson_of_probability a b γ hθ (box_probability hd ha hC he b γ hθ)

theorem half_scaling : Scaling (fun _ : Fin 2 => (1:ℝ)/2) := by
  constructor
  · intro i; norm_num
  · norm_num [Fin.sum_univ_two]

theorem log_above {A : ℝ} (hA : 2 < A) :
    ∀ᵐ α : Torus 2, Poisson (points (near (perturb A)) 0 α) 0 (fun _ => 1/2) := by
  obtain ⟨C,hC,he⟩ := energyBound_near_perturb hA
  exact joint_poisson le_rfl (coordInj_near_perturb (by linarith)) hC he 0 0 half_scaling

end PPC
