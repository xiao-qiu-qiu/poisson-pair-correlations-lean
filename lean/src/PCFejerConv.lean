import PCFejerPoly
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Convolution of a real trigonometric polynomial with an indicator. -/

open MeasureTheory Finset
namespace PPC.Fejer
noncomputable section

def conv (S : Set Circle) (f : Circle → ℝ) (t : Circle) : ℝ :=
  ∫ u in S, f (t - u)

private theorem wave_sub (n : ℤ) (t u : Circle) :
    fourier n (t - u) = fourier (-n) u * fourier n t := by
  rw [sub_eq_add_neg, add_comm, fourier_apply, smul_add, smul_neg,
    AddCircle.toCircle_add, _root_.Circle.coe_mul, fourier_apply, neg_smul, fourier_apply]

theorem conv_coeff {D : ℕ} {f : Circle → ℝ}
    (hf : Band D (fun t => (f t : ℂ))) (S : Set Circle) :
    ∃ c : ℤ → ℂ, (∀ n, ‖c n‖ ≤ (∫ u, |f u|) * volume.real S) ∧
      c 0 = ↑((∫ u, f u) * volume.real S) ∧ ∀ t, trigEval D c t = conv S f t := by
  obtain ⟨b, hb⟩ := hf
  let a (n : ℤ) := ∫ t : Circle, (f t : ℂ) * fourier (-n) t
  let v (n : ℤ) := ∫ u in S, fourier (-n) u
  refine ⟨fun n => a n * v n, ?_, ?_, ?_⟩
  · intro n
    have ha : ‖a n‖ ≤ ∫ t, |f t| := by
      unfold a
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl]
    have hv : ‖v n‖ ≤ volume.real S := by
      simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
        (f := fun u => fourier (-n) u) (C := 1) (measure_lt_top volume S)
        (fun u _ => (norm_wave _ u).le)
    rw [norm_mul]
    exact mul_le_mul ha hv (norm_nonneg _) ((norm_nonneg _).trans ha)
  · simp only [a, v, neg_zero, fourier_zero, mul_one, integral_complex_ofReal, setIntegral_const,
      Complex.real_smul, Complex.ofReal_mul]
  · intro t
    have he : (conv S f t : ℂ) = ∑ n ∈ modes D, a n * v n * fourier n t := by
      rw [conv, ← integral_complex_ofReal]
      simp_rw [hb, wave_sub, ← mul_assoc]
      rw [integral_finsetSum]
      · refine sum_congr rfl fun n hn => ?_
        rw [integral_mul_const, integral_const_mul, ← extract hb hn]
      · exact fun _ _ => (int_cont (by fun_prop)).integrableOn
    exact (congrArg Complex.re he).symm

theorem conv_nonneg {f : Circle → ℝ} (hf : ∀ u, 0 ≤ f u) (S : Set Circle) (t : Circle) :
    0 ≤ conv S f t := integral_nonneg (fun u => hf (t - u))

theorem conv_le {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f u ≤ g u) (hg0 : ∀ u, 0 ≤ g u) (S : Set Circle) (t : Circle) :
    conv S f t ≤ ∫ u, g u := by
  have hi := int_cont (show Continuous fun u => g (t - u) by fun_prop)
  rw [← integral_sub_left_eq_self g volume t]
  exact (integral_mono (int_cont (show Continuous fun u => f (t - u) by fun_prop)).integrableOn
    hi.integrableOn (fun u => h (t - u))).trans
    (setIntegral_le_integral hi (ae_of_all _ fun u => hg0 (t - u)))

theorem conv_inside {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f u ≤ g u) {d : ℝ} (htail : ∀ u, d ≤ ‖u‖ → f u ≤ 0)
    {x t : Circle} {r : ℝ} (ht : dist t x < r) :
    (∫ u, f u) ≤ conv (Metric.ball x (r + d)) g t := by
  rw [conv, ← integral_indicator measurableSet_ball, ← integral_sub_left_eq_self f volume t]
  refine integral_mono (int_cont (by fun_prop)) ((int_cont (by fun_prop)).indicator
    measurableSet_ball) ?_
  intro u
  by_cases hu : u ∈ Metric.ball x (r + d)
  · rw [Set.indicator_of_mem hu]
    exact h _
  · rw [Set.indicator_of_notMem hu]
    apply htail
    rw [Metric.mem_ball, not_lt] at hu
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle u t x]

theorem conv_outside {f : Circle → ℝ} {d : ℝ} (htail : ∀ u, d ≤ ‖u‖ → f u ≤ 0)
    {x t : Circle} {r : ℝ} (ht : r ≤ dist t x) :
    conv (Metric.ball x (r - d)) f t ≤ 0 := by
  rw [conv, ← integral_indicator measurableSet_ball]
  refine integral_nonpos fun u => ?_
  by_cases hu : u ∈ Metric.ball x (r - d)
  · rw [Set.indicator_of_mem hu]
    apply htail
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hu
    linarith [dist_triangle t u x]
  · rw [Set.indicator_of_notMem hu, Pi.zero_apply]

end
end PPC.Fejer
