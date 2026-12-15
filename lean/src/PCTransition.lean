import PCJoint
import PCSharp
import PCSlow
import PCShell
import PCRecurrence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The critical logarithmic exponent, including the boundary case. -/

open Filter MeasureTheory

namespace PPC

theorem twin_recurrence (ρ σ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1/2)
    (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∀ᵐ α : Torus 2, ∃ᶠ j : ℕ in atTop, ∃ p : ℕ × ℕ,
      0 < p.1 ∧ p.1 ≤ 16 * 16 ^ j ∧ p.2 ≤ 16 * 16 ^ j ∧
      α ∈ twin p.1 p.2 (ρ / ((16 ^ j : ℕ) : ℝ) ^ 2) (σ / j) := by
  obtain ⟨c,K,r,hc,hK,hr,hr',hm,hcov⟩ := Shell.bounds hρ hρ' hσ hσ'
  have h := ae_frequently_of_cov Shell.S (Shell.A ρ σ) hc hK hr hr'
    (fun j p _ => Shell.A_measurable _ _ j p) hm hcov
  filter_upwards [h] with α hα
  refine hα.mono ?_
  rintro j ⟨p,hp,hp'⟩
  obtain ⟨⟨h1,h2⟩,⟨_,h4⟩,_⟩ := Shell.mem_S.mp hp
  exact ⟨p,(Shell.R_pos j).trans h1,h2,h4,hp'⟩

theorem slow_diverges {v : ℕ → ℤ} (hv : Slow v) :
    ∀ᵐ α : Torus 2, Diverges (points (near v) 0 α) (fun _ => 1/2) :=
  slow_diverges_of_twin twin_recurrence hv

theorem log_below {A : ℝ} (hA : 0 < A) (hA' : A ≤ 2) :
    ∀ᵐ α : Torus 2, Diverges (points (near (perturb A)) 0 α) (fun _ => 1/2) :=
  slow_diverges (slow_perturb hA hA')

theorem Diverges.not_poisson {d : ℕ} {x : ℕ → Torus d} {θ : Fin d → ℝ}
    (h : Diverges x θ) : ¬ Poisson x 0 θ := by
  intro hP
  have he : cube d 1 = Metric.closedBall (0 : Fin d → ℝ) 1 := by
    ext y
    simp [cube, Metric.mem_closedBall, pi_norm_le_iff_of_nonneg zero_le_one]
  have hB : Bornology.IsBounded (cube d 1) := by rw [he]; exact Metric.isBounded_closedBall
  have hj : volume (frontier (cube d 1)) = 0 := by
    rw [he]
    exact measure_mono_null Metric.frontier_closedBall_subset_sphere
      (Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero)
  have hl := hP _ hB hj
  have hf := h 1 one_pos (volume.real (cube d 1) + 1)
  exact hf (hl.eventually (ge_mem_nhds (lt_add_one _)) |>.mono fun _ hle => not_lt.mpr hle)

/-- For each fixed positive `A`, the exact phase transition holds off one null set. -/
theorem log_transition {A : ℝ} (hA : 0 < A) :
    ∀ᵐ α : Torus 2,
      (Poisson (points (near (perturb A)) 0 α) 0 (fun _ => 1/2) ↔ 2 < A) ∧
      (Diverges (points (near (perturb A)) 0 α) (fun _ => 1/2) ↔ A ≤ 2) := by
  rcases lt_or_ge 2 A with ha | ha
  · filter_upwards [log_above ha] with α hp
    exact ⟨iff_of_true hp ha, iff_of_false (fun hd => hd.not_poisson hp) ha.not_ge⟩
  · filter_upwards [log_below hA ha] with α hd
    exact ⟨iff_of_false hd.not_poisson ha.not_gt, iff_of_true hd ha⟩

end PPC
