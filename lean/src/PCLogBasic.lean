import PCDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinate injectivity and the oscillation on the last half of the interval. -/

open Real Finset Filter

namespace PPC

theorem perturb_mono {A : ℝ} (hA : 0 < A) : Monotone (perturb A) := by
  intro m n hmn
  apply Int.floor_mono
  apply Real.rpow_le_rpow (log_natCast_nonneg m) _ hA.le
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simpa [hm] using log_natCast_nonneg n
  exact log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

theorem coordInj_near_perturb {A : ℝ} (hA : 0 < A) :
    CoordInj (near (perturb A)) := by
  intro i
  refine StrictMono.injective ?_
  intro m n hmn
  have h : (m : ℤ) < n := by exact_mod_cast hmn
  rcases i with ⟨_ | _ | i, hi⟩
  · exact h
  · exact add_lt_add_of_lt_of_le h (perturb_mono hA hmn.le)
  · omega

private lemma pow_increment {A x y : ℝ} (hA : 0 < A) (hA' : A ≤ 2)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    y ^ A - x ^ A ≤ 2 * y * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ A)
    (fun t => A * t ^ (A - 1)) hxy (continuous_rpow_const hA.le).continuousOn
    (fun t ht => hasDerivAt_rpow_const (.inl (by linarith [ht.1])))
  have hc1 : 1 ≤ c := hx.trans hc.1.le
  have ht : c ^ (A - 1) ≤ y := by
    refine (rpow_le_rpow_of_exponent_le hc1 (show A - 1 ≤ 1 by linarith)).trans ?_
    simpa using hc.2.le
  have hcy := mul_le_mul hA' ht (Real.rpow_nonneg (by linarith) _) (by norm_num)
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp hs]
  exact mul_le_mul_of_nonneg_right hcy (sub_nonneg.mpr hxy.le)

theorem slow_perturb {A : ℝ} (hA : 0 < A) (hA' : A ≤ 2) :
    Slow (perturb A) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * log 2 + 1, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (1 + log 2))] with N hN
  intro n hn
  obtain ⟨hn, hnN⟩ := mem_Ioc.mp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN0 : 0 < (N : ℝ) := hn0.trans_le (by exact_mod_cast hnN)
  have hdiff : log N - log n ≤ log 2 := by
    have hle : (N : ℝ) ≤ 2 * n := by exact_mod_cast (show N ≤ 2 * n by omega)
    have h := log_le_log hN0 hle
    rw [Real.log_mul (by norm_num) hn0.ne'] at h
    linarith
  have hpow := pow_increment hA hA' (x := log n) (by linarith)
    (log_le_log hn0 (by exact_mod_cast hnN : (n : ℝ) ≤ N))
  have hmono : (perturb A n : ℝ) ≤ perturb A N := by
    exact_mod_cast perturb_mono hA hnN
  rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
  unfold perturb
  linarith [Int.lt_floor_add_one (log n ^ A), Int.floor_le (log N ^ A),
    mul_le_mul_of_nonneg_left hdiff (log_natCast_nonneg N)]

end PPC
