import PCLogBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! Two applications of the mean value theorem control equal rounded differences. -/

open Real Filter

namespace PPC.LogTransition
noncomputable section

private def f (A x : ℝ) := log x ^ A
private def slope (A x : ℝ) := A * log x ^ (A - 1) / x
private def curvature (A x : ℝ) :=
  A * log x ^ (A - 2) * (log x - (A - 1)) / x ^ 2

private lemma deriv_f (A : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (f A) (slope A x) x := by
  have hx0 : 0 < x := by linarith
  have h := (Real.hasDerivAt_log hx0.ne').rpow_const (p := A) (.inl (log_pos hx).ne')
  unfold slope
  convert h using 1 <;> try rfl
  ring

private lemma deriv_slope (A : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (slope A) (-curvature A x) x := by
  have hx0 : 0 < x := by linarith
  have hp := (Real.hasDerivAt_log hx0.ne').rpow_const (p := A - 1) (.inl (log_pos hx).ne')
  have h := (hp.const_mul A).div (hasDerivAt_id' x) hx0.ne'
  have he : log x ^ (A - 1) = log x ^ (A - 2) * log x := by
    rw [show A - 1 = A - 2 + 1 by ring, rpow_add (log_pos hx), rpow_one]
  convert h using 1 <;> try rfl
  unfold curvature
  rw [he, show A - 1 - 1 = A - 2 by ring]
  field_simp
  ring

private lemma rectangle_mvt (A : ℝ) {t h k : ℝ} (ht : 1 < t) (hh : 0 < h)
    (hk : 0 < k) :
    ∃ z ∈ Set.Icc t (t + h + k),
      f A (t + h) + f A (t + k) - f A t - f A (t + h + k) =
        curvature A z * h * k := by
  have hd : ∀ x ∈ Set.Icc t (t + h),
      HasDerivAt (fun u => f A u - f A (u + k)) (slope A x - slope A (x + k)) x := by
    intro x hx
    have hx1 := ht.trans_le hx.1
    have hc := (deriv_f A (x := x + k) (by linarith)).comp x
      ((hasDerivAt_id' x).add_const k)
    rw [mul_one] at hc
    exact (deriv_f A hx1).sub hc
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope
    (fun u => f A u - f A (u + k)) (fun u => slope A u - slope A (u + k))
    (show t < t + h by linarith)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hc1 := ht.trans hc.1
  obtain ⟨z, hz, hq⟩ := exists_hasDerivAt_eq_slope (slope A) (fun u => -curvature A u)
    (show c < c + k by linarith)
    (fun x hx => (deriv_slope A (hc1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => deriv_slope A (hc1.trans hx.1))
  refine ⟨z, ⟨(hc.1.trans hz.1).le, by linarith [hz.2, hc.2]⟩, ?_⟩
  rw [add_sub_cancel_left, eq_div_iff hh.ne'] at hs
  rw [add_sub_cancel_left, eq_div_iff hk.ne'] at hq
  linarith only [hs, congrArg (fun u => u * h) hq]

private lemma curvature_bound {A N x : ℝ} (hA : 2 < A) (hN : 0 < N)
    (hlarge : 4 * A ≤ log N) (hx : √N ≤ x) (hxN : x ≤ N) :
    log N ^ (A - 1) ≤ 2 ^ (A - 1) * (curvature A x * N ^ 2) := by
  have hx0 := (Real.sqrt_pos.2 hN).trans_le hx
  have hlog := Real.log_le_log (Real.sqrt_pos.2 hN) hx
  rw [Real.log_sqrt hN.le] at hlog
  have hl : 0 < log x := by linarith
  have hfac : log x ≤ A * (log x - (A - 1)) := by
    have h : 0 ≤ log x - (A - 1) := by linarith
    linarith [mul_le_mul_of_nonneg_right hA.le h]
  have hc : 0 ≤ curvature A x := by
    unfold curvature
    have hp : 0 ≤ log x - (A - 1) := by linarith
    have ha : 0 < A := by linarith
    positivity
  calc
    _ ≤ (2 * log x) ^ (A - 1) :=
      rpow_le_rpow (by linarith) (by linarith) (by linarith)
    _ = 2 ^ (A - 1) * (log x ^ (A - 2) * log x) := by
      rw [Real.mul_rpow (by norm_num) hl.le]
      congr 1
      rw [show A - 1 = A - 2 + 1 by ring, rpow_add hl, rpow_one]
    _ ≤ 2 ^ (A - 1) * (log x ^ (A - 2) * (A * (log x - (A - 1)))) := by
      gcongr
    _ = 2 ^ (A - 1) * (curvature A x * x ^ 2) := by
      unfold curvature
      rw [div_mul_cancel₀ _ (by positivity)]
      ring
    _ ≤ _ := by gcongr

private lemma rounded_rectangle {A : ℝ} {t h k : ℕ}
    (he : perturb A (t + h) + perturb A (t + k) =
      perturb A t + perturb A (t + h + k)) :
    f A (t + h) + f A (t + k) - f A t - f A (t + h + k) ≤ 2 := by
  have he' : (perturb A (t + h) : ℝ) + perturb A (t + k) =
      (perturb A t : ℝ) + perturb A (t + h + k) := by exact_mod_cast he
  unfold perturb at he'
  unfold f
  push_cast at he'
  linarith only [he', Int.lt_floor_add_one (log (t + (h : ℝ)) ^ A),
    Int.lt_floor_add_one (log (t + (k : ℝ)) ^ A), Int.floor_le (log t ^ A),
    Int.floor_le (log (t + (h : ℝ) + k) ^ A)]

private lemma step_bound {A : ℝ} (hA : 2 < A) {N t h k : ℕ}
    (hN : 1 < (N : ℝ)) (hlarge : 4 * A ≤ log N)
    (ht : √(N : ℝ) ≤ t) (hh : 0 < h) (hk : 0 < k) (hmax : t + h + k ≤ N)
    (he : perturb A (t + h) + perturb A (t + k) =
      perturb A t + perturb A (t + h + k)) :
    log N ^ (A - 1) * h * k ≤ 2 ^ (A - 1) * 2 * (N : ℝ) ^ 2 := by
  have ht1 : 1 < (t : ℝ) := by simpa using (Real.sqrt_lt_sqrt zero_le_one hN).trans_le ht
  obtain ⟨z, hz, hz'⟩ := rectangle_mvt A ht1
    (show 0 < (h : ℝ) by exact_mod_cast hh) (show 0 < (k : ℝ) by exact_mod_cast hk)
  have hc := curvature_bound hA (by linarith : 0 < (N : ℝ)) hlarge (ht.trans hz.1)
    (hz.2.trans (by exact_mod_cast hmax))
  have hq := rounded_rectangle he
  rw [hz'] at hq
  calc
    _ ≤ 2 ^ (A - 1) * (curvature A z * (N : ℝ) ^ 2) * h * k := by gcongr
    _ = 2 ^ (A - 1) * (curvature A z * h * k) * (N : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

private lemma small_factor {N L t u v : ℝ} (hN : 0 ≤ N) (_hL : 0 ≤ L)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hLN : L ≤ √N)
    (htN : t ≤ √N) (huN : u ≤ N) (hvN : v ≤ N) :
    L * (t * u * v) ≤ N ^ 3 := by
  calc
    _ ≤ √N * (√N * N * N) := by gcongr
    _ = N ^ 3 := by rw [← mul_assoc, ← mul_assoc, ← sq, Real.sq_sqrt hN]; ring

/-- Shift both steps by one to include the two families of degenerate rectangles.
Then a small starting index and a zero step obey the same product estimate. -/
lemma rectangle_bound {A : ℝ} (hA : 2 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ t h k : ℕ, 1 ≤ t → t + h + k ≤ N →
      perturb A (t + h) + perturb A (t + k) = perturb A t + perturb A (t + h + k) →
      log N ^ (A - 1) * ((t : ℝ) * (h + 1 : ℕ) * (k + 1 : ℕ)) ≤ B * (N : ℝ) ^ 3 := by
  let B : ℝ := 1 + 8 * 2 ^ (A - 1)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, lt_of_lt_of_le zero_lt_one hB, ?_⟩
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlittle := isLittleO_log_rpow_rpow_atTop (A - 1) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlim.eventually (eventually_ge_atTop (4 * A)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlittle.eventuallyLE,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)]
    with N hlarge hsmall hN
  intro t h k ht hmax he
  have hL : 0 ≤ log N ^ (A - 1) := Real.rpow_nonneg (log_natCast_nonneg N) _
  have hLN : log N ^ (A - 1) ≤ √(N : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hsmall
  have hroot : 1 ≤ √(N : ℝ) := by simpa using (Real.sqrt_lt_sqrt zero_le_one hN).le
  have htN : (t : ℝ) ≤ N := by exact_mod_cast (show t ≤ N by omega)
  have hhN : ((h + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show h + 1 ≤ N by omega)
  have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show k + 1 ≤ N by omega)
  have hbase := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 3) hB
  rcases le_total (t : ℝ) √(N : ℝ) with hs | hs
  · exact (small_factor (by positivity) hL (by positivity) (by positivity) (by positivity)
      hLN hs hhN hkN).trans hbase
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hd := small_factor (by positivity) hL zero_le_one (by positivity) (by positivity)
      hLN hroot htN hkN
    simpa using hd.trans hbase
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hd := small_factor (by positivity) hL zero_le_one (by positivity) (by positivity)
      hLN hroot htN hhN
    simpa using hd.trans hbase
  have hd := step_bound hA hN hlarge hs hh hk hmax he
  have hh' : ((h + 1 : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast (show h + 1 ≤ 2 * h by omega)
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  calc
    _ ≤ log N ^ (A - 1) * ((N : ℝ) * (2 * h) * (2 * k)) := by gcongr
    _ = 4 * N * (log N ^ (A - 1) * h * k) := by ring
    _ ≤ 4 * N * (2 ^ (A - 1) * 2 * (N : ℝ) ^ 2) := by gcongr
    _ = (8 * 2 ^ (A - 1)) * (N : ℝ) ^ 3 := by ring
    _ ≤ B * (N : ℝ) ^ 3 := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end PPC.LogTransition
