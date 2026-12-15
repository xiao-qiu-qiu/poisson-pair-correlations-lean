import PCFejerBounds
import PCFejerConv
import Mathlib.MeasureTheory.Group.AddCircle

/-! Pointwise upper and lower polynomials for a ball, with explicit error terms. -/

open MeasureTheory
namespace PPC.Fejer
noncomputable section

private theorem ball_vol (x : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    volume.real (Metric.ball x r) = 2 * r := by
  rw [measureReal_def, measure_congr AddCircle.closedBall_ae_eq_ball.symm,
    AddCircle.volume_closedBall, min_eq_right (by linarith : 2 * r ≤ 1),
    ENNReal.toReal_ofReal (by positivity)]

variable {D : ℕ} {d η r : ℝ}

private theorem Kernels.low_norm (k : Kernels D d η) (hη : η ≤ 1 / 2) :
    (∫ t, |k.low t|) ≤ 2 := by
  have hp := int_cont k.pos_band.real_cont
  have hl := int_cont k.low_band.real_cont
  have h (t : Circle) : |k.low t| ≤ 2 * k.pos t - k.low t := by
    rw [abs_le]
    constructor <;> linarith [k.nonneg t, k.le t]
  refine (integral_mono hl.abs ((hp.const_mul 2).sub hl) h).trans ?_
  change (∫ t, 2 * k.pos t - k.low t) ≤ 2
  rw [integral_sub (hp.const_mul 2) hl, integral_const_mul, k.unit]
  linarith [k.close]

theorem Kernels.sandwich (k : Kernels D d η) (hd : 0 < d) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hr : d < r) (hr2 : r + d < 1 / 2) (x : Circle) :
    ∃ lo hi : ℤ → ℂ,
      (∀ h, ‖lo h‖ ≤ 4 * (r + d)) ∧ (∀ h, ‖hi h‖ ≤ 4 * (r + d)) ∧
      ‖lo 0 - ↑(2 * r)‖ ≤ 2 * d + 4 * η * (r + d) ∧
      ‖hi 0 - ↑(2 * r)‖ ≤ 2 * d + 4 * η * (r + d) ∧
      ∀ t, trigEval D lo t ≤ (Metric.ball x r).indicator (1 : Circle → ℝ) t ∧
        (Metric.ball x r).indicator (1 : Circle → ℝ) t ≤ trigEval D hi t := by
  have hr0 := hd.trans hr
  let upper := fun t => (1 + 2 * η) * k.pos t
  have hb : Band D (fun t => (upper t : ℂ)) := by
    simpa only [upper, Complex.ofReal_mul] using k.pos_band.scale (↑(1 + 2 * η) : ℂ)
  have hu (t) : 0 ≤ upper t := mul_nonneg (by positivity) (k.nonneg t)
  have hm : (∫ t, upper t) = 1 + 2 * η := by
    unfold upper
    rw [integral_const_mul, k.unit, mul_one]
  obtain ⟨lo, hlo, hlo0, hloEval⟩ := conv_coeff k.low_band (Metric.ball x (r - d))
  obtain ⟨hi, hhi, hhi0, hhiEval⟩ := conv_coeff hb (Metric.ball x (r + d))
  have hv := ball_vol x (sub_pos.mpr hr) (by linarith)
  have hv' := ball_vol x (by positivity : 0 < r + d) hr2
  have hlow : (∫ t, k.low t) ≤ 1 :=
    (integral_mono (int_cont k.low_band.real_cont) (int_cont k.pos_band.real_cont) k.le).trans
      k.unit.le
  refine ⟨lo, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    refine (hlo h).trans ?_
    rw [hv]
    nlinarith [mul_le_mul_of_nonneg_right (k.low_norm hη2) (sub_nonneg.mpr hr.le)]
  · intro h
    refine (hhi h).trans ?_
    simp only [abs_of_nonneg (hu _), hm, hv']
    nlinarith [mul_le_mul_of_nonneg_right hη2 (by positivity : 0 ≤ r + d)]
  · rw [hlo0, hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := mul_le_mul_of_nonneg_right k.close (sub_nonneg.mpr hr.le)
    have h2 := mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hr.le)
    constructor <;> nlinarith [mul_pos hη hd, mul_pos hη hr0]
  · rw [hhi0, hv', hm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (1 + 2 * η) * (2 * (r + d)) - 2 * r = 2 * d + 4 * η * (r + d) by ring,
      abs_of_nonneg (by positivity)]
  · intro t
    rw [hloEval, hhiEval]
    by_cases ht : t ∈ Metric.ball x r
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      refine ⟨(conv_le k.low_band.real_cont k.pos_band.real_cont k.le k.nonneg _ _).trans
        k.unit.le, ?_⟩
      have h1 := k.close.trans (conv_inside k.low_band.real_cont k.pos_band.real_cont k.le
        k.tail (Metric.mem_ball.mp ht))
      have h2 : conv (Metric.ball x (r + d)) upper t =
          (1 + 2 * η) * conv (Metric.ball x (r + d)) k.pos t := integral_const_mul _ _
      rw [h2]
      exact le_trans (by nlinarith : 1 ≤ (1 + 2 * η) * (1 - η))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    · rw [Set.indicator_of_notMem ht]
      exact ⟨conv_outside k.tail (not_lt.mp (mt Metric.mem_ball.mpr ht)), conv_nonneg hu _ _⟩

end
end PPC.Fejer
