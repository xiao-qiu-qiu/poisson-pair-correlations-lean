import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Uniform divisor estimate, adapted from `moving-targets-ds/src/DSArithmetic.lean`. -/

open Finset
namespace PPC

/-- Only the primes below `2^(1/ν)` need a constant in the prime power estimate. -/
theorem divisor_bound (ν : ℝ) (hν : 0 < ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ν := by
  let N := ⌈(2 : ℝ) ^ ν⁻¹⌉₊
  let d := (2 : ℝ) ^ ν - 1
  let B := 1 + d⁻¹
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hν)
  have hB : 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr hd.le)
  have hBd : 1 ≤ B * d := by
    unfold B
    rw [add_mul, inv_mul_cancel₀ hd.ne', one_mul]
    exact le_add_of_nonneg_left hd.le
  refine ⟨B ^ N, one_le_pow₀ hB, ?_⟩
  intro n hn
  have hsmall : #{p ∈ n.primeFactors | p < N} ≤ N := by
    refine le_trans ?_ (card_range N).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) (b : ℕ) :
      (b : ℝ) + 1 ≤ (if p < N then B else 1) * ((p : ℝ) ^ b) ^ ν := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (b : ℝ) ν,
        Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    split
    · have hl := one_add_mul_le_pow (show -2 ≤ d by linarith) b
      have hu : 1 + d ≤ (p : ℝ) ^ ν := by
        simpa [d] using Real.rpow_le_rpow (by norm_num) hp2 hν.le
      calc
        _ ≤ B * (1 + (b : ℝ) * d) := by
          nlinarith [mul_le_mul_of_nonneg_left hBd (Nat.cast_nonneg (α := ℝ) b)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_left₀ (by linarith) hu b))
          (zero_le_one.trans hB)
    · rename_i h
      have ht : (2 : ℝ) ^ ν⁻¹ ≤ p :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
      have he : (2 : ℝ) ≤ (p : ℝ) ^ ν := by
        simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hν.ne'] using
          Real.rpow_le_rpow (by positivity) ht hν.le
      rw [one_mul]
      exact le_trans (by simpa [add_comm, one_add_one_eq_two] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) b)
        (pow_le_pow_left₀ (by norm_num) he b)
  have hp : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < N then B else 1) *
          ((p : ℝ) ^ n.factorization p) ^ ν :=
      prod_le_prod₀ (fun _ _ => by positivity) fun p h => hlocal p h _
    _ = B ^ #{p ∈ n.primeFactors | p < N} * (n : ℝ) ^ ν := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, Real.finsetProd_rpow
        n.primeFactors (fun p : ℕ => (p : ℝ) ^ n.factorization p) (fun _ _ => by positivity), hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hsmall) (by positivity)

end PPC
