import PCOddDefs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Dirichlet weights and the common geometric majorant for odd prime factors. -/

open Finset
namespace PPC.Odd
noncomputable section

variable {w s : ℝ} {p : ℕ}

def kernel (w s : ℝ) : ℕ →* ℝ where
  toFun n := if n = 0 then 0 else w ^ oddOmega n / (n : ℝ) ^ s
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn)]
    rw [oddOmega_mul hm hn, pow_add, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_comm]

lemma kernel_apply (w s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    kernel w s n = w ^ oddOmega n / (n : ℝ) ^ s := ite_eq_right hn

lemma kernel_nonneg (hw : 0 < w) (s : ℝ) (n : ℕ) : 0 ≤ kernel w s n := by
  by_cases hn : n = 0
  · simp [hn, kernel]
  rw [kernel_apply w s hn]
  positivity

def ratio (w : ℝ) := max (1 / 2 : ℝ) (w / 3)

lemma ratio_lt (hw : w < 3) : ratio w < 1 := by
  unfold ratio
  exact max_lt (by norm_num) (by linarith)

lemma prime_weight_le (hw : w < 3) (hp : p.Prime) : w ^ oddOmega p ≤ 3 := by
  rw [oddOmega_prime hp]
  split <;> simp
  linarith

lemma kernel_prime_le (hw : 0 < w) (hs : 1 ≤ s) (hp : p.Prime) :
    kernel w s p ≤ ratio w := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : (p : ℝ) ≤ (p : ℝ) ^ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (p : ℝ)) hs
  rw [kernel_apply w s hp.ne_zero, oddOmega_prime hp, ratio]
  split
  · rw [pow_zero]
    exact (one_div_le_one_div_of_le (by norm_num) (h2.trans ht)).trans (le_max_left _ _)
  · rename_i hne
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    rw [pow_one]
    exact (div_le_div_of_nonneg_left hw.le (by norm_num) (h3.trans ht)).trans (le_max_right _ _)

lemma kernel_prime_lt (hw : 0 < w) (hw3 : w < 3) (hs : 1 ≤ s) (hp : p.Prime) :
    ‖kernel w s p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hw s p)]
  exact (kernel_prime_le hw hs hp).trans_lt (ratio_lt hw3)

lemma log_series : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n)
    (sq_nonneg _)) (fun n => ?_) hs
  calc
    _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num))
        (sq_nonneg _)
    _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow]
      have he : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      rw [he]
      field_simp

end
end PPC.Odd
