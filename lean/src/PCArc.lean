import PCDefs
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Lemmas

/-! Single-coordinate arc probabilities and overlap by finite translation averaging. -/

open MeasureTheory Finset

namespace PPC
noncomputable section

def arc (a : ℤ) (x : Circle) (r : ℝ) : Set Circle :=
  {t : Circle | dist (a • t) x < r}

theorem arc_measurable (a : ℤ) (x : Circle) (r : ℝ) :
    MeasurableSet (arc a x r) :=
  (isOpen_lt (by fun_prop : Continuous fun t : Circle => dist (a • t) x)
    continuous_const).measurableSet

theorem arc_volume {a : ℤ} (ha : a ≠ 0) (x : Circle) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) :
    volume.real (arc a x r) = 2 * r := by
  have hp : MeasurePreserving (fun t : Circle => a • t) volume volume :=
    AddMonoidHom.measurePreserving (f := DistribSMul.toAddMonoidHom Circle a)
      (by change Continuous fun t : Circle => a • t; fun_prop)
      (fun t => ⟨DivisibleBy.div t a, DivisibleBy.div_cancel t ha⟩) rfl
  change volume.real ((fun t : Circle => a • t) ⁻¹' Metric.ball x r) = _
  rw [hp.measureReal_preimage measurableSet_ball.nullMeasurableSet, measureReal_def,
    measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall,
    min_eq_right (by linarith : 2 * r ≤ 1), ENNReal.toReal_ofReal (by positivity)]

private theorem grid_injective (q : ℚ) (k : ℕ → ℤ) :
    Set.InjOn (fun i : ℕ => q.num * i - (q.den : ℤ) * k i) ↑(range q.den) := by
  intro i hi j hj he
  have hd : (q.den : ℤ) ∣ q.num * (j - (i : ℤ)) := by
    refine ⟨k j - k i, ?_⟩
    dsimp only at he
    linear_combination -he
  have hg : Int.gcd (q.den : ℤ) q.num = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using q.reduced.symm.gcd_eq_one
  have hm : (i : ℤ) ≡ (j : ℤ) [ZMOD (q.den : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Int.dvd_of_dvd_mul_right_of_gcd_one hd hg)
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp hi),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp hj)] at hm
  exact_mod_cast hm

/-- Lift each hit to the nearest integer, then dilate by the reduced denominator.
The resulting integers are distinct modulo that denominator and lie in one interval. -/
private theorem grid_count (q : ℚ) (z : Circle) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ range q.den, if ‖z + (((q : ℝ) * i : ℝ) : Circle)‖ < r
      then (1 : ℝ) else 0) ≤ 2 * r * q.den + 1 := by
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, (u : Circle) = z :=
    ⟨(AddCircle.equivIoc (1 : ℝ) 0 z).val, AddCircle.coe_equivIoc⟩
  let k (i : ℕ) := round (u + (q : ℝ) * i)
  let L := (-r - u) * q.den
  let U := (r - u) * q.den
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hLU : L ≤ U := mul_le_mul_of_nonneg_right (by linarith) hd.le
  rw [sum_boole]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (t := Ioc ⌊L⌋ ⌊U⌋) _ ?_ ((grid_injective q k).mono (filter_subset _ _)))) ?_
  · intro i hi
    have h := (mem_filter.mp hi).2
    rw [← AddCircle.coe_add, UnitAddCircle.norm_eq, abs_lt] at h
    have hq : (q : ℝ) * q.den = q.num := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
    have he : ((q.num * i - (q.den : ℤ) * k i : ℤ) : ℝ) =
        ((q : ℝ) * i - k i) * q.den := by
      push_cast
      rw [← hq]
      ring
    rw [mem_coe, mem_Ioc, Int.floor_lt, Int.le_floor, he]
    exact ⟨mul_lt_mul_of_pos_right (by dsimp [k]; linarith [h.1]) hd,
      mul_le_mul_of_nonneg_right (by dsimp [k]; linarith [h.2]) hd.le⟩
  · have hc := Int.card_Ioc_of_le _ _ (Int.floor_mono hLU)
    rw [← Int.cast_natCast, hc, Int.cast_sub]
    have hw : U - L = 2 * r * q.den := by dsimp [L, U]; ring
    linarith [Int.lt_floor_add_one L, Int.floor_le U]

private def shift (b : ℤ) (i : ℕ) : Circle := ((i / (b : ℝ) : ℝ) : Circle)

private theorem shift_fixed {b : ℤ} (hb : b ≠ 0) (i : ℕ) (t : Circle) :
    b • (t + shift b i) = b • t := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [smul_add, shift, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hb']
  have hi : ((i : ℝ) : Circle) = 0 := by
    simpa only [nsmul_eq_mul, mul_one] using
      (AddCircle.coe_nsmul (1 : ℝ) (n := i) (x := (1 : ℝ))).trans
        (by rw [AddCircle.coe_period, smul_zero])
  rw [hi, add_zero]

private theorem shift_dist (a b : ℤ) (i : ℕ) (x t : Circle) :
    dist (a • (t + shift b i)) x =
      ‖(a • t - x) + (((((a : ℚ) / b : ℚ) : ℝ) * i : ℝ) : Circle)‖ := by
  rw [dist_eq_norm, smul_add, add_sub_right_comm, shift, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← mul_div_assoc,
    div_mul_eq_mul_div]

/-- Sum over the translates before integrating, using Haar invariance for each term. -/
private theorem average_le {E F : Set Circle} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (b : ℤ) (n : ℕ) (C : ℝ)
    (h : ∀ t : Circle, (∑ i ∈ range n, E.indicator (1 : Circle → ℝ) (t + shift b i)) ≤
      F.indicator (fun _ => C) t) :
    (n : ℝ) * volume.real E ≤ volume.real F * C := by
  let f (i : ℕ) (t : Circle) := E.indicator (1 : Circle → ℝ) (t + shift b i)
  have h1 : Integrable (E.indicator (1 : Circle → ℝ)) volume :=
    (integrable_const (1 : ℝ)).indicator hE
  have hf (i : ℕ) (_ : i ∈ range n) : Integrable (f i) volume :=
    ((measurePreserving_add_right volume (shift b i)).integrable_comp
      h1.aestronglyMeasurable).mpr h1
  have heq (i : ℕ) : (∫ t, f i t) = volume.real E :=
    (integral_add_right_eq_self (E.indicator (1 : Circle → ℝ)) (shift b i)).trans
      (integral_indicator_one hE)
  have hle := integral_mono (integrable_finsetSum (range n) hf)
    ((integrable_const C).indicator hF) h
  rw [integral_finsetSum _ hf, integral_indicator_const _ hF, smul_eq_mul] at hle
  simpa only [heq, sum_const, card_range, nsmul_eq_mul] using hle

/-- Translations by `i / b` fix the second arc and sample the first on a full grid. -/
private theorem arc_inter_den_le (a : ℤ) {b : ℤ} (hb : b ≠ 0)
    (x y : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    volume.real (arc a x r ∩ arc b y r) ≤
      (2 * r)^2 + (2 * r) * (((a : ℚ) / b).den : ℝ)⁻¹ := by
  let q := (a : ℚ) / b
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hF := arc_measurable b y r
  have hE := (arc_measurable a x r).inter hF
  apply (mul_le_mul_iff_right₀ hd).mp
  refine (average_le hE hF b q.den (2 * r * q.den + 1) ?_).trans ?_
  · intro t
    by_cases ht : dist (b • t) y < r
    · simp only [Set.indicator, Set.mem_inter_iff, arc, Set.mem_ofPred_eq, shift_fixed hb,
        ht, and_true, ↓reduceIte, Pi.one_apply, shift_dist]
      exact grid_count q (a • t - x) hr
    · simp [Set.indicator, arc, shift_fixed hb, ht]
  · rw [arc_volume hb y hr hr']
    change 2 * r * (2 * r * q.den + 1) ≤
      (q.den : ℝ) * ((2 * r)^2 + (2 * r) * (q.den : ℝ)⁻¹)
    apply le_of_eq
    field_simp

/-- Arbitrary centres and signed frequencies, with absolute error constant one. -/
theorem arc_inter_le {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    volume.real (arc a x r ∩ arc b y r) ≤
      (2 * r)^2 + (2 * r) * (height ((a : ℚ) / (b : ℚ)) : ℝ)⁻¹ := by
  let q := (a : ℚ) / b
  unfold height
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]
    exact arc_inter_den_le a hb x y hr hr'
  · have hq : q ≠ 0 := div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)
    rw [max_eq_left h, ← Rat.den_inv_of_ne_zero hq, Set.inter_comm]
    dsimp only [q]
    rw [inv_div]
    exact arc_inter_den_le b ha y x hr hr'

end
end PPC
