import PCOddEuler
import PCOddChebyshev

/-! The odd-part frequency weight in §5 of `JointPoisson.tex`. -/

open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace PPC

namespace Odd

private lemma log_split (w : ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, w ^ oddOmega n * Real.log n =
      ∑ m ∈ Icc 1 X, w ^ oddOmega m * ∑ k ∈ Icc 1 (X / m), weighted w k := by
  have hrow (n) (hn : n ∈ Icc 1 X) :
      w ^ oddOmega n * Real.log n =
        ∑ m ∈ Icc 1 X, if m ∣ n then w ^ oddOmega m * weighted w (n / m) else 0 := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hd : n.divisors = (Icc 1 X).filter fun m => m ∣ n := by
      ext m
      rw [Nat.mem_divisors, mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,
        (Nat.le_of_dvd hn0 h.1).trans (mem_Icc.mp hn).2⟩, h.1⟩, fun h => ⟨h.2, hn0.ne'⟩⟩
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Nat.sum_div_divisors n,
      mul_sum, ← sum_filter, ← hd]
    refine sum_congr rfl fun m hm => ?_
    have hmn := (Nat.mem_divisors.mp hm).1
    have he := Nat.mul_div_cancel' hmn
    have hne : m * (n / m) ≠ 0 := by rw [he]; exact hn0.ne'
    have ho := oddOmega_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [he] at ho
    rw [ho, pow_add, weighted, mul_assoc]
  rw [sum_congr rfl hrow, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  have him : ((Icc 1 X).filter fun n => m ∣ n) = (Icc 1 (X / m)).image (m * ·) := by
    ext n
    rw [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn, hX⟩, ⟨k, rfl⟩⟩
      refine ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hm0).mpr (by rwa [mul_comm])⟩, rfl⟩
      exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hn))
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hk0, hle⟩ := mem_Icc.mp hk
      exact ⟨⟨Nat.mul_pos hm0 hk0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hle⟩,
        dvd_mul_right _ _⟩
  rw [← sum_filter, him, sum_image (mul_right_injective₀ hm0.ne').injOn, mul_sum]
  exact sum_congr rfl fun k _ => by rw [Nat.mul_div_cancel_left k hm0]

/-- The residual logarithm is controlled by the same harmonic sum. -/
lemma reduce_to_harmonic {w C : ℝ} (hw : 0 < w) (hc : 0 < C)
    (hC : ∀ X : ℕ, ∑ k ∈ Icc 1 X, weighted w k ≤ C * X) (X : ℕ) :
    (∑ n ∈ Icc 1 X, w ^ oddOmega n) * (1 + Real.log X) ≤
      (C + 1) * X * ∑ n ∈ Icc 1 X, w ^ oddOmega n / (n : ℝ) := by
  let H := ∑ n ∈ Icc 1 X, w ^ oddOmega n / (n : ℝ)
  have hlog : ∑ n ∈ Icc 1 X, w ^ oddOmega n * Real.log n ≤ C * X * H := by
    unfold H
    rw [log_split, mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hdiv : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X m
    refine (mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left hdiv hc.le))
      (by positivity : 0 ≤ w ^ oddOmega m)).trans ?_
    exact le_of_eq (by ring)
  calc
    _ ≤ (∑ n ∈ Icc 1 X, w ^ oddOmega n * Real.log n) + X * H := by
      unfold H
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hnx⟩ := mem_Icc.mp hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hx' : (0 : ℝ) < X := hn'.trans_le (Nat.cast_le.mpr hnx)
      have h := Real.log_le_sub_one_of_pos (div_pos hx' hn')
      rw [Real.log_div hx'.ne' hn'.ne'] at h
      refine (mul_le_mul_of_nonneg_left (show 1 + Real.log X ≤ Real.log n + X / (n : ℝ)
        by linarith only [h]) (by positivity : 0 ≤ w ^ oddOmega n)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ C * X * H + X * H := add_le_add hlog le_rfl
    _ = _ := by unfold H; ring

end Odd

/-- Uniform mean bound for the multiplicative odd-part weight, including `0 < w < 1`. -/
theorem oddOmega_mean (w : ℝ) (hw : 0 < w) (hw3 : w < 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Icc 1 X, w ^ oddOmega n ≤ K * (X : ℝ) * (1 + Real.log X) ^ (w - 1) := by
  obtain ⟨C, hc, hC⟩ := Odd.weighted_bound hw hw3
  obtain ⟨D, hd, hD⟩ := Odd.harmonic_bound hw hw3
  refine ⟨(C + 1) * D, by positivity, ?_⟩
  intro X hX
  have hl : 0 < 1 + Real.log X := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_natCast_nonneg X)
  apply (mul_le_mul_iff_left₀ hl).mp
  refine (Odd.reduce_to_harmonic hw hc hC X).trans
    ((mul_le_mul_of_nonneg_left (hD X hX) (by positivity : 0 ≤ (C + 1) * X)).trans ?_)
  rw [mul_assoc _ ((1 + Real.log X) ^ (w - 1)), ← Real.rpow_add_one hl.ne',
    sub_add_cancel]
  exact le_of_eq (by ring)

end PPC
