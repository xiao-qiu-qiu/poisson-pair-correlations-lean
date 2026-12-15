import PCStrip
import PCLift

/-! Thin strips in the last half-window force divergence for all positive cube sizes. -/

open Filter Finset MeasureTheory
namespace PPC

variable {d : ℕ} {x : ℕ → Torus d} {θ : Fin d → ℝ}

def HasStrips (x : ℕ → Torus d) (θ : Fin d → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ N : ℕ in atTop, ∃ (h : Fin d → ℤ) (c : Circle), h ≠ 0 ∧
    (∀ i, |(h i : ℝ)| ≤ δ * (N : ℝ) ^ θ i) ∧
    ∀ n ∈ Ioc (N / 2) N, ‖(∑ i, h i • x n i) - c‖ ≤ δ

theorem HasStrips.diverges (hx : HasStrips x θ) (hθ : Scaling θ) : Diverges x θ := by
  intro s hs R
  let δ := stripConstant d s / (|R| + 2)
  have hc := stripConstant_pos d hs
  have hδ : 0 < δ := by unfold δ; positivity
  have hR : R < stripConstant d s / δ - 1 := by
    have he : stripConstant d s / δ = |R| + 2 := by
      unfold δ
      field_simp
    rw [he]
    linarith [le_abs_self R]
  refine ((hx δ hδ).and_eventually
    ((eventually_gt_atTop 0).and (closeCount_le_pairCount x hθ hs))).mono ?_
  rintro N ⟨⟨h, c, hh, hb, hw⟩, hN, hcount⟩
  exact hR.trans_le ((closeCount_lower_of_strip hθ hs hN hh hb hw).trans hcount)

/-- A countable decreasing family of widths suffices to obtain one full-measure set. -/
theorem ae_hasStrips (x : Torus d → ℕ → Torus d) (θ : Fin d → ℝ)
    (hx : ∀ δ : ℝ, 0 < δ → ∀ᵐ α : Torus d, ∃ᶠ N : ℕ in atTop,
      ∃ (h : Fin d → ℤ) (c : Circle), h ≠ 0 ∧
        (∀ i, |(h i : ℝ)| ≤ δ * (N : ℝ) ^ θ i) ∧
        ∀ n ∈ Ioc (N / 2) N, ‖(∑ i, h i • x α n i) - c‖ ≤ δ) :
    ∀ᵐ α : Torus d, HasStrips (x α) θ := by
  have hall := ae_all_iff.mpr (fun k : ℕ => hx (1 / (k + 1 : ℝ)) (by positivity))
  filter_upwards [hall] with α hα
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine (hα k).mono ?_
  rintro N ⟨h, c, hh, hb, hw⟩
  exact ⟨h, c, hh, fun i => (hb i).trans (mul_le_mul_of_nonneg_right hk.le (by positivity)),
    fun n hn => (hw n hn).trans hk.le⟩

end PPC
