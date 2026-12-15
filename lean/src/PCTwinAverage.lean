import PCTwinBase
import Mathlib.Data.Int.GCD

/-! Averaging over shifts of a circle observation and rounding to a kernel grid. -/

open MeasureTheory
namespace PPC.Twin
noncomputable section

/-- Choose a translate separately for each `t`. Only the enlarged set is integrated,
so measurability of the choice of translates is unnecessary. -/
theorem translate_bound {X : Type*} [AddCommGroup X] [MeasureSpace X] [MeasurableAdd X]
    [IsProbabilityMeasure (volume : Measure X)] [Measure.IsAddRightInvariant (volume : Measure X)]
    {A B : Set X} {C : Set Circle} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) {p : X → Circle} (hp : Measurable p)
    (h : ∀ t : Circle, ∃ u : X, ∀ x, x + u ∈ A → x ∈ B ∧ p x + t ∈ C) :
    volume.real A ≤ volume.real B * volume.real C := by
  let S := {z : X × Circle | z.1 ∈ B ∧ p z.1 + z.2 ∈ C}
  have hS : MeasurableSet S := (hB.preimage measurable_fst).inter
    (hC.preimage ((hp.comp measurable_fst).add measurable_snd))
  have hlow : volume A ≤ (volume.prod volume) S := by
    rw [Measure.prod_apply_symm hS]
    have hle (t : Circle) : volume A ≤ volume ((fun x => (x, t)) ⁻¹' S) := by
      obtain ⟨u, hu⟩ := h t
      rw [← (measurePreserving_add_right volume u).measure_preimage hA.nullMeasurableSet]
      exact measure_mono (fun x hx => hu x hx)
    simpa using lintegral_mono (μ := volume) hle
  have he : (volume.prod volume) S = volume B * volume C := by
    rw [Measure.prod_apply hS]
    have hx : (fun x => volume (Prod.mk x ⁻¹' S)) = B.indicator (fun _ => volume C) := by
      funext x
      by_cases hb : x ∈ B
      · rw [Set.indicator_of_mem hb]
        have hs : Prod.mk x ⁻¹' S = (fun t => p x + t) ⁻¹' C := by
          ext t
          simp [S, hb]
        rw [hs, (measurePreserving_add_left volume (p x)).measure_preimage hC.nullMeasurableSet]
      · simp [S, hb]
    rw [hx, lintegral_indicator hB, setLIntegral_const, mul_comm]
  rw [he] at hlow
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (by finiteness) hlow

/-- Round a lift of `t` to a multiple of `g / d`, allowing either sign of `d`. -/
theorem grid_approx {d : ℤ} (hd : d ≠ 0) {g : ℕ} (hg : 0 < g) (t : Circle) :
    ∃ w : Circle, d • w = 0 ∧ ‖t - g • w‖ ≤ (g : ℝ) / d.natAbs := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : Circle) = t :=
    ⟨(AddCircle.equivIoc (1 : ℝ) 0 t).val, AddCircle.coe_equivIoc⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hg' : (g : ℝ) ≠ 0 := by positivity
  let n := round (x * d / g)
  refine ⟨((n / (d : ℝ) : ℝ) : Circle), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hd']
    simpa only [zsmul_eq_mul, mul_one] using
      (AddCircle.coe_zsmul (1 : ℝ) (n := n) (x := (1 : ℝ))).trans
        (by rw [AddCircle.coe_period, smul_zero])
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    refine (round_le _ 0).trans ?_
    have he : x - g * ((n : ℝ) / d) = (x * d / g - n) * (g / (d : ℝ)) := by
      field_simp
    rw [Int.cast_zero, sub_zero, he, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (g : ℝ)),
      Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_left (by positivity) ((abs_sub_round _).trans (by norm_num))

def strip (k : ℕ) (s : ℝ) : Set Circle := {x | ‖k • x‖ < s}

theorem strip_measurable (k : ℕ) (s : ℝ) : MeasurableSet (strip k s) :=
  (isOpen_lt (by fun_prop : Continuous fun x : Circle => ‖k • x‖)
    continuous_const).measurableSet

private theorem strip_le {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    volume.real (strip k s) ≤ 2 * s := by
  by_cases hs2 : s < 1 / 2
  · have he : strip k s = arc k 0 s := by ext; simp [strip, arc]
    rw [he, arc_volume (by positivity) 0 hs hs2]
  · exact (show volume.real (strip k s) ≤ 1 by simp).trans (by linarith)

variable {k k' : ℕ} {s s' ε : ℝ}

private theorem approx_strip (k : ℕ) (hk' : 0 < k') (t : Circle) :
    ∃ u : Circle, k' • u = 0 ∧
      ‖t - k • u‖ ≤ 1 / (((k : ℚ) / k').den : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_right k hk'
  obtain ⟨w, hw, he⟩ := grid_approx (d := (k' : ℤ)) (by positivity) hg t
  refine ⟨k.gcdA k' • w, ?_, ?_⟩
  · rw [← natCast_zsmul, smul_comm, hw, smul_zero]
  · have heq : k • (k.gcdA k' • w) = k.gcd k' • w := by
      rw [← natCast_zsmul, ← natCast_zsmul w (k.gcd k'), Nat.gcd_eq_gcd_ab,
        add_smul, mul_smul, mul_smul, smul_comm (k' : ℤ), hw, smul_zero, add_zero]
    rw [heq]
    refine he.trans (le_of_eq ?_)
    have hk0 : (k' : ℤ) ≠ 0 := by positivity
    have hd : ((k : ℚ) / k').den = k' / k.gcd k' := by
      rw [← Int.cast_natCast k, ← Int.cast_natCast k', Rat.intCast_div_eq_divInt,
        Rat.den_divInt, ite_eq_right hk0, Int.gcd_eq_natAbs, Int.natAbs_natCast,
        Int.natAbs_natCast, Nat.gcd_comm k' k]
    rw [Int.natAbs_natCast, hd, Nat.cast_div (Nat.gcd_dvd_right k k')
        (by positivity : (k.gcd k' : ℝ) ≠ 0), one_div, inv_div]

private theorem strip_pair_den (hk : 0 < k) (hk' : 0 < k')
    (hs : 0 < s) (hs2 : s < 1 / 2) (hs' : 0 < s') (hε : 0 ≤ ε) :
    volume.real (strip k (s + k * ε) ∩ strip k' (s' + k' * ε)) ≤
      4 * s * s' + 2 / (((k : ℚ) / k').den : ℝ) + 2 * (k + (k' : ℝ)) * ε := by
  let d := (((k : ℚ) / k').den : ℝ)
  let B := strip k' (s' + k' * ε)
  have hd : 0 < d := Nat.cast_pos.mpr (Rat.den_pos _)
  have hB := strip_measurable k' (s' + k' * ε)
  have hA := (strip_measurable k (s + k * ε)).inter hB
  have hc : MeasurableSet (Metric.ball (0 : Circle) (s + k * ε + 1 / d)) := measurableSet_ball
  refine (translate_bound hA hB hc (p := fun x => k • x) (by fun_prop) ?_).trans ?_
  · intro t
    obtain ⟨u, hu, he⟩ := approx_strip k hk' t
    refine ⟨u, fun x hx => ?_⟩
    change ‖k • (x + u)‖ < s + k * ε ∧ ‖k' • (x + u)‖ < s' + k' * ε at hx
    rw [smul_add k', hu, add_zero] at hx
    refine ⟨hx.2, ?_⟩
    rw [Metric.mem_ball, dist_zero_right,
      show k • x + t = k • (x + u) + (t - k • u) by rw [smul_add]; abel]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hx.1 he)
  · have hball (a : ℝ) : Metric.ball (0 : Circle) a = strip 1 a := by
      ext x
      simp [strip]
    rw [hball]
    have h1 : volume.real B ≤ 1 := by simp
    have h2 : volume.real B ≤ 2 * (s' + k' * ε) := strip_le hk' (by positivity)
    refine (mul_le_mul_of_nonneg_left (strip_le (by decide : 0 < 1) (by positivity))
      measureReal_nonneg).trans ?_
    change volume.real B * (2 * (s + k * ε + 1 / d)) ≤
      4 * s * s' + 2 / d + 2 * (k + (k' : ℝ)) * ε
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * s)
    have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (k * ε + 1 / d))
    have h5 := mul_le_mul_of_nonneg_right hs2.le (by positivity : 0 ≤ 4 * k' * ε)
    rw [div_eq_mul_inv (2 : ℝ) d, one_div]
    rw [one_div] at h4
    linarith only [h3, h4, h5]

/-- Unequal auxiliary widths. The thickening cost is linear even when one arc saturates. -/
theorem strip_pair (hk : 0 < k) (hk' : 0 < k')
    (hs : 0 < s) (hs2 : s < 1 / 2) (hs' : 0 < s') (hs2' : s' < 1 / 2) (hε : 0 ≤ ε) :
    volume.real (strip k (s + k * ε) ∩ strip k' (s' + k' * ε)) ≤
      4 * s * s' + 2 / (height ((k : ℚ) / k') : ℝ) + 2 * (k + (k' : ℝ)) * ε := by
  let q := (k : ℚ) / k'
  unfold height
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]
    exact strip_pair_den hk hk' hs hs2 hs' hε
  · have hq : q ≠ 0 := div_ne_zero (by positivity) (by positivity)
    rw [max_eq_left h, ← Rat.den_inv_of_ne_zero hq, Set.inter_comm]
    dsimp only [q]
    rw [inv_div, mul_right_comm 4 s s', add_comm (k : ℝ)]
    exact strip_pair_den hk' hk hs' hs2' hs hε

end
end PPC.Twin
