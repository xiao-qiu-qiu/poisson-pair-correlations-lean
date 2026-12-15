import PCFejerPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The square and the fourth power of a geometric sum. -/

open Finset MeasureTheory
open scoped ComplexConjugate Real
namespace PPC.Fejer
noncomputable section

def dir (H : ℕ) (t : Circle) : ℂ := ∑ n ∈ Ico 0 (H : ℤ), fourier n t
def sq (H : ℕ) (t : Circle) : ℝ := ‖dir H t‖ ^ 2
def mass (H : ℕ) : ℝ := ∫ t, sq H t ^ 2

theorem sq_nonneg (H : ℕ) (t : Circle) : 0 ≤ sq H t := _root_.sq_nonneg _

theorem sq_band {H D : ℕ} (h : H ≤ D) :
    Band D (fun t => (sq H t : ℂ)) := by
  simp only [sq, Complex.ofReal_pow, ← Complex.mul_conj', dir, map_sum, sum_mul, mul_sum]
  refine band_sum _ fun i hi => band_sum _ fun j hj => ?_
  simp only [mem_Ico] at hi hj
  have hm : j + -i ∈ modes D := by simp only [modes, mem_Icc]; omega
  simpa only [one_mul, fourier_add, fourier_neg] using wave hm 1

theorem sq_cont (H : ℕ) : Continuous (sq H) := by
  unfold sq dir
  fun_prop

theorem integral_sq (H : ℕ) : (∫ t, sq H t) = H := by
  have h := energy_eq (s := Ico 0 (H : ℤ)) (c := fun _ => 1) (f := dir H)
    (by intro t; simp only [dir, one_mul])
  simpa only [sq, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one,
    Int.card_Ico, sub_zero, Int.toNat_natCast] using h

theorem mass_lb {H : ℕ} (hH : 0 < H) : (H : ℝ)^3 ≤ 3 * mass H := by
  have hp : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have h0 : sq H 0 = (H : ℝ)^2 := by
    simp [sq, dir, Int.card_Ico]
  have h := (sq_band (le_refl H)).at_zero
  simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg H _)] at h
  rw [h0] at h
  have hm : 0 ≤ mass H := integral_nonneg (fun _ => by positivity)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (H : ℝ))).mp
  calc
    _ = ((H : ℝ)^2)^2 := by ring
    _ ≤ (2 * H + 1 : ℝ) * mass H := h
    _ ≤ (H : ℝ) * (3 * mass H) := by nlinarith

private theorem chord (t : Circle) : 2 * ‖t‖ ≤ ‖fourier 1 t - 1‖ := by
  obtain ⟨x, rfl, hx⟩ : ∃ x : ℝ, (x : Circle) = t ∧ |x| ≤ 1 / 2 := by
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, (u : Circle) = t :=
      ⟨(AddCircle.equivIoc (1 : ℝ) 0 t).val, AddCircle.coe_equivIoc⟩
    have hz : ((round u : ℝ) : Circle) = 0 := by
      simpa only [zsmul_eq_mul, mul_one] using
        (AddCircle.coe_zsmul (1 : ℝ) (n := round u) (x := (1 : ℝ))).trans
          (by rw [AddCircle.coe_period, smul_zero])
    exact ⟨u - round u, by rw [AddCircle.coe_sub, hz, sub_zero], abs_sub_round _⟩
  have hn : ‖(x : Circle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hx)
  have hs := Real.mul_abs_le_abs_sin (x := π * x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  rw [hn, fourier_coe_apply, show (2 * (π : ℂ) * Complex.I * (↑(1 : ℤ) : ℂ) * x / ↑(1 : ℝ)) =
      Complex.I * ↑(2 * π * x : ℝ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show 2 * π * x / 2 = π * x by ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (Real.sin (π * x))]

theorem dir_bound (H : ℕ) (t : Circle) : ‖dir H t‖ * ‖t‖ ≤ 1 := by
  have hw (n : ℕ) : fourier (n : ℤ) t = fourier 1 t ^ n := by
    induction n with
    | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
    | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]
  have he : dir H t = ∑ i ∈ range H, fourier 1 t ^ i := by
    simp only [dir, Int.Ico_eq_finset_map, sub_zero, Int.toNat_natCast, sum_map,
      Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      zero_add, hw]
  have ha := mul_le_mul_of_nonneg_left (chord t) (norm_nonneg (dir H t))
  rw [← norm_mul, he, geom_sum_mul] at ha
  have hb := norm_sub_le (fourier 1 t ^ H) 1
  rw [norm_pow, norm_wave, one_pow, norm_one] at hb
  rw [he]
  linarith

end
end PPC.Fejer
