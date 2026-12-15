import PCDenseBoxes
import PCDenseMoment
import Mathlib.Tactic.FieldSimp

/-! Infinitely many thin resonant strips at the logarithmic endpoint, §6 of `JointPoisson.tex`. -/

open MeasureTheory Filter Finset
namespace PPC
noncomputable section

namespace Dense

private def radius (δ : ℝ) (N : ℕ) := δ / ((N : ℝ) * Real.log N)

private lemma radius_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ radius δ N ∧ 2 * radius δ N ≤ 1 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * δ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with N hn hl
  change 1 ≤ Real.log N at hl
  have hp : 0 < (N : ℝ) := (by positivity : 0 < 2 * δ).trans_le hn
  have hlog : 0 < Real.log N := zero_lt_one.trans_le hl
  unfold radius
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact hn.trans (le_mul_of_one_le_right hp.le hl)

private lemma shell_mass {d B : ℕ} {θ : Fin (d + 2) → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hB : 1 < B)
    (hl : ∀ᶠ j : ℕ in atTop, c * (B ^ (j + 1) : ℕ) ≤ ((shell θ δ B j).card : ℝ)) :
    ∀ᶠ j : ℕ in atTop, (2 * c * δ / Real.log B) * (1 / (j + 1 : ℝ)) ≤
      ∑ v ∈ shell θ δ B j, volume.real (event v (radius δ (B ^ (j + 1)))) := by
  filter_upwards [hl, (scale_tendsto hB).eventually (radius_small hδ)] with j hj hr
  have hlog := Real.log_pos (by exact_mod_cast hB : (1 : ℝ) < B)
  have hp : 0 < B := by omega
  have he (v) (hv : v ∈ shell θ δ B j) :
      volume.real (event v (radius δ (B ^ (j + 1)))) = 2 * radius δ (B ^ (j + 1)) :=
    event_volume (shell_mem hδ hv).1 hr.1 hr.2
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (mul_nonneg (by norm_num) hr.1))
  apply le_of_eq
  unfold radius
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  field_simp

end Dense

open PPC.Dense in
/-- Almost every parameter admits arbitrarily late resonances in the anisotropic box. -/
theorem ae_dense_strip {d : ℕ} {θ : Fin d → ℝ} (hd : 2 ≤ d) (hθ : Scaling θ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ α : Torus d, ∃ᶠ N : ℕ in atTop, ∃ h : Fin d → ℤ, h ≠ 0 ∧
      (∀ i, |(h i : ℝ)| ≤ δ * (N : ℝ) ^ θ i) ∧
      ‖∑ i, h i • α i‖ ≤ δ / ((N : ℝ) * Real.log N) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨B, hB, c, hc, hl⟩ := shell_lower hθ hδ
  have hlog := Real.log_pos (by exact_mod_cast hB : (1 : ℝ) < B)
  have hhit := ae_block_hits (μ := volume) (shell θ δ B)
    (fun j v => event v (radius δ (B ^ (j + 1)))) (fun _ _ => event_measurable _ _)
    (by
      intro j v hv k w hw hne
      apply event_inter (shell_mem hδ hv).1 (shell_mem hδ hw).1
      rintro rfl
      exact hne (shell_unique hθ hδ hB hv hw) rfl)
    (by positivity : 0 < 2 * c * δ / Real.log B) (shell_mass hδ hB hl)
  filter_upwards [hhit] with α hα
  apply (scale_tendsto hB).frequently
  refine hα.mono ?_
  rintro j ⟨v, hv, ha⟩
  obtain ⟨hp, hs⟩ := shell_mem hδ hv
  refine ⟨coeff v, hp.ne_zero, hs, ?_⟩
  change (∑ i, coeff v i • α i) ∈ Metric.closedBall (0 : Circle) _ at ha
  simpa only [Metric.mem_closedBall, dist_zero_right, radius] using ha

end
end PPC
