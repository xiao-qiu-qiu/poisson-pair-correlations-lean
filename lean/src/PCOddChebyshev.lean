import PCOddKernel
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's bound for the first powers, with a summable geometric tail. -/

open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace PPC.Odd
noncomputable section

variable {w : ℝ}

def weighted (w : ℝ) (n : ℕ) := w ^ oddOmega n * Λ n

lemma weighted_nonneg (hw : 0 < w) (n : ℕ) : 0 ≤ weighted w n :=
  mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg

private lemma high_power {p k X : ℕ} (hw : 0 < w) (hw3 : w < 3) (hp : p.Prime)
    (hle : p ^ (k + 2) ≤ X) :
    weighted w (p ^ (k + 2)) ≤ 9 * X * (Real.log p / (p : ℝ) ^ 2) * ratio w ^ k := by
  have hpp := hp.pos
  have hlog := Real.log_natCast_nonneg p
  have hx : kernel w 1 p ≤ 3 / p := by
    rw [kernel_apply _ _ hp.ne_zero, Real.rpow_one]
    exact div_le_div_of_nonneg_right (prime_weight_le hw3 hp) (by positivity)
  have hx2 : kernel w 1 p ^ 2 ≤ 9 / (p : ℝ) ^ 2 := by
    simpa only [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using
      pow_le_pow_left₀ (kernel_nonneg hw 1 p) hx 2
  have hk := pow_le_pow_left₀ (kernel_nonneg hw 1 p) (kernel_prime_le hw le_rfl hp) k
  have hr : 0 ≤ ratio w := (kernel_nonneg hw 1 p).trans (kernel_prime_le hw le_rfl hp)
  rw [weighted, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  calc
    _ = ((p ^ (k + 2) : ℕ) : ℝ) * kernel w 1 (p ^ (k + 2)) * Real.log p := by
      rw [kernel_apply _ _ (pow_ne_zero _ hp.ne_zero), Real.rpow_one, mul_div_cancel₀ _ (by positivity)]
    _ ≤ X * (ratio w ^ k * (9 / (p : ℝ) ^ 2)) * Real.log p := by
      rw [map_pow, pow_add (kernel w 1 p)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.cast_le.mpr hle) (mul_le_mul hk hx2 (by positivity) (by positivity))
          (mul_nonneg (pow_nonneg (kernel_nonneg hw 1 p) _) (sq_nonneg _)) (by positivity)) hlog
    _ = _ := by ring

private lemma high_sum (hw3 : w < 3) (X : ℕ) :
    ∑ a ∈ X.primesLE ×ˢ range X, 9 * X * (Real.log a.1 / (a.1 : ℝ) ^ 2) * ratio w ^ a.2 ≤
      9 * X * (∑' n : ℕ, Real.log n / (n : ℝ) ^ 2) * (1 - ratio w)⁻¹ := by
  have hr : 0 ≤ ratio w := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _)
  have hg := (summable_geometric_of_lt_one hr (ratio_lt hw3)).sum_le_tsum (range X)
    (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one hr (ratio_lt hw3)] at hg
  have hl := log_series.sum_le_tsum X.primesLE (fun n _ =>
    div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  rw [sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum]
  have hz : 0 ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 :=
    tsum_nonneg (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hg
    (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma weighted_bound (hw : 0 < w) (hw3 : w < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∑ n ∈ Icc 1 X, weighted w n ≤ C * X := by
  classical
  let Z := ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2
  have hz : 0 ≤ Z := tsum_nonneg (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  have hr := sub_pos.mpr (ratio_lt hw3)
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  refine ⟨3 * Real.log 4 + 9 * Z * (1 - ratio w)⁻¹, by positivity, ?_⟩
  intro X
  let power (a : ℕ × ℕ) := a.1 ^ (a.2 + 2)
  let T := (X.primesLE ×ˢ range X).filter fun a => power a ≤ X
  have hpp : (Icc 1 X).filter IsPrimePow ⊆ X.primesLE ∪ T.image power := by
    intro n hn
    obtain ⟨hb, hpow⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hle := (mem_Icc.mp hb).2
    have hpX : p ≤ X := (Nat.le_self_pow hk.ne' p).trans hle
    have hkX : k < X := (Nat.lt_pow_self hp.one_lt).trans_le hle
    rw [mem_union]
    by_cases h : k = 1
    · left
      rw [h, pow_one]
      exact Nat.mem_primesLE.mpr ⟨hpX, hp⟩
    right
    have he : power (p, k - 2) = p ^ k := by
      change p ^ (k - 2 + 2) = _
      rw [Nat.sub_add_cancel (by omega : 2 ≤ k)]
    exact mem_image.mpr ⟨(p, k - 2), mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpX, hp⟩, mem_range.mpr (by dsimp; omega)⟩, he.trans_le hle⟩, he⟩
  have hfirst : ∑ p ∈ X.primesLE, weighted w p ≤ 3 * (Real.log 4 * X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) X)) (by norm_num : (0 : ℝ) ≤ 3))
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    rw [weighted, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    exact mul_le_mul_of_nonneg_right (prime_weight_le hw3 hpr) (Real.log_natCast_nonneg _)
  have hhigh : ∑ n ∈ T.image power, weighted w n ≤ 9 * X * Z * (1 - ratio w)⁻¹ := by
    refine (sum_image_le_of_nonneg (fun _ _ => weighted_nonneg hw _)).trans ?_
    refine le_trans ?_ (high_sum hw3 X)
    refine le_trans (sum_le_sum fun a ha => high_power (k := a.2) hw hw3
      (Nat.mem_primesLE.mp (mem_product.mp (mem_filter.mp ha).1).1).2 (mem_filter.mp ha).2) ?_
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => ?_
    have hr0 : 0 ≤ ratio w := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _)
    have hl := Real.log_natCast_nonneg a.1
    positivity
  rw [← sum_filter_of_ne (p := IsPrimePow) (by
    intro n _ hn
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hn))]
  refine (sum_le_sum_of_subset_of_nonneg hpp (fun n _ _ => weighted_nonneg hw n)).trans ?_
  refine le_trans ?_ ((add_le_add hfirst hhigh).trans (le_of_eq (by ring)))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun n _ => weighted_nonneg hw n)

end
end PPC.Odd
