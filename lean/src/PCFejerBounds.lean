import PCFejerKernel

/-! A positive normalized kernel and a signed kernel dominated by it. -/

open MeasureTheory
namespace PPC.Fejer
noncomputable section

structure Kernels (D : ℕ) (d η : ℝ) where
  pos : Circle → ℝ
  low : Circle → ℝ
  pos_band : Band D (fun t => (pos t : ℂ))
  low_band : Band D (fun t => (low t : ℂ))
  nonneg : ∀ t, 0 ≤ pos t
  le : ∀ t, low t ≤ pos t
  tail : ∀ t, d ≤ ‖t‖ → low t ≤ 0
  unit : (∫ t, pos t) = 1
  close : 1 - η ≤ ∫ t, low t

theorem Band.real_cont {f : Circle → ℝ} {D : ℕ}
    (hf : Band D (fun t => (f t : ℂ))) : Continuous f :=
  Complex.continuous_re.comp hf.continuous

private theorem cost_bound {H : ℕ} (hH : 0 < H) {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hsize : 3 ≤ η * ((H : ℝ) * d) ^ 2) :
    (d⁻¹)^2 * H ≤ η * mass H := by
  have h1 := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) H)
  have h2 := mul_le_mul_of_nonneg_left (mass_lb hH) (by positivity : 0 ≤ η * d^2)
  rw [inv_pow, inv_mul_le_iff₀ (by positivity : 0 < d^2)]
  linarith only [h1, h2]

/-- Subtracting the square kernel forces the lower kernel to be nonpositive
past `d`. The integral loss is at most `3 / (H * d)²`. -/
theorem kernels {H : ℕ} (hH : 0 < H) {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hsize : 3 ≤ η * ((H : ℝ) * d) ^ 2) : Nonempty (Kernels (H + H) d η) := by
  have hm : 0 < mass H := by
    linarith [mass_lb hH, show 0 < (H : ℝ)^3 by positivity]
  let a : ℝ := (d⁻¹)^2
  let p := fun t => (mass H)⁻¹ * (sq H t)^2
  let q := fun t => (mass H)⁻¹ * (a * sq H t)
  have hp : Band (H + H) (fun t => (p t : ℂ)) := by
    have hs := sq_band (le_refl H)
    simpa only [p, Complex.ofReal_mul, Complex.ofReal_pow, pow_two] using
      (hs.mul hs).scale (↑(mass H)⁻¹ : ℂ)
  have hq : Band (H + H) (fun t => (q t : ℂ)) := by
    simpa only [q, Complex.ofReal_mul] using
      ((sq_band (Nat.le_add_right H H)).scale a).scale (↑(mass H)⁻¹ : ℂ)
  have hi : (∫ t, p t) = 1 := by
    unfold p
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  refine ⟨⟨p, fun t => p t - q t, hp, ?_, ?_, ?_, ?_, hi, ?_⟩⟩
  · simpa only [Complex.ofReal_sub] using hp.sub hq
  · intro t
    unfold p
    positivity
  · intro t
    have := sq_nonneg H t
    exact sub_le_self _ (by unfold q a; positivity)
  · intro t ht
    have hdir : ‖dir H t‖ ≤ d⁻¹ := by
      rw [← one_div, le_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (dir_bound H t)
    apply sub_nonpos.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (mass H)⁻¹)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdir 2) (sq_nonneg H t)
  · rw [integral_sub (int_cont hp.real_cont) (int_cont hq.real_cont), hi]
    apply sub_le_sub_left
    unfold q
    rw [integral_const_mul, integral_const_mul, integral_sq, inv_mul_le_iff₀ hm, mul_comm (mass H)]
    exact cost_bound hH hd hη hsize

end
end PPC.Fejer
