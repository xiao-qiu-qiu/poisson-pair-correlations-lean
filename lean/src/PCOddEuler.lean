import PCOddKernel
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite Euler products for the Rankin estimate. -/

open Finset
namespace PPC.Odd
noncomputable section

variable {w s : ℝ}

def euler (w s : ℝ) (X : ℕ) :=
  ∏ p ∈ (X + 1).primesBelow, (1 - kernel w s p)⁻¹

lemma euler_sum (hw : 0 < w) (hw3 : w < 3) (hs : 1 ≤ s) (X : ℕ) :
    HasSum (fun n : (X + 1).smoothNumbers => kernel w s n) (euler w s X) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := kernel w s) (fun hp => kernel_prime_lt hw hw3 hs hp) (X + 1)).2

lemma sum_kernel_le (hw : 0 < w) (hw3 : w < 3) (hs : 1 ≤ s) (X : ℕ) :
    ∑ n ∈ Icc 1 X, kernel w s n ≤ euler w s X := by
  classical
  let f : ↥(Icc 1 X) → (X + 1).smoothNumbers := fun n =>
    ⟨n.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun a : (X + 1).smoothNumbers => a.val) h)
  have he := euler_sum hw hw3 hs X
  rw [← he.tsum_eq]
  refine le_trans ?_ (he.summable.sum_le_tsum ((Icc 1 X).attach.image f)
    (fun _ _ => kernel_nonneg hw s _))
  rw [sum_image hf.injOn]
  exact (sum_attach _ (kernel w s)).symm.le

private lemma zeta_partial (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [Real.zero_rpow (by linarith : -s ≠ 0)] <;> positivity
  let M := N - 1
  have hm : 1 ≤ M := by unfold M; omega
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have ha : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (↑(1 : ℕ) : ℝ) M) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
  have hi := ha.sum_le_integral_Ico hm
  rw [sum_Ico_add' (fun i : ℕ => (i : ℝ) ^ (-s)), Nat.cast_one,
    integral_rpow (.inr ⟨by linarith, by rw [Set.uIcc_of_le hm']; simp⟩),
    Real.one_rpow] at hi
  rw [show N = M + 1 by unfold M; omega, ← sum_range_add_sum_Ico _ (show 2 ≤ M + 1 by omega)]
  refine add_le_add ?_ (hi.trans ?_)
  · norm_num [sum_range_succ, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [show -s + 1 = -(s - 1) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hs'.le

lemma euler_one_le (hs : 1 < s) (X : ℕ) : euler 1 s X ≤ 1 + 1 / (s - 1) := by
  have he := euler_sum (w := 1) zero_lt_one (by norm_num) hs.le X
  have hk (n : ℕ) : kernel 1 s n = (n : ℝ) ^ (-s) := by
    by_cases hn : n = 0
    · simp [kernel, hn, Real.zero_rpow (by linarith : -s ≠ 0)]
    rw [kernel_apply _ _ hn, one_pow, one_div, Real.rpow_neg (by positivity)]
  rw [← he.tsum_eq]
  simp_rw [hk]
  have hsum := Real.summable_nat_rpow.mpr (by linarith : -s < -1)
  exact (hsum.tsum_subtype_le _ _ (fun _ => by positivity)).trans
    (hsum.tsum_le_of_sum_range_le (zeta_partial hs))

private lemma factor_pos (hw : 0 < w) (hw3 : w < 3) (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    0 < (1 - kernel w s p)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr ((kernel_prime_le hw hs hp).trans_lt (ratio_lt hw3)))

private lemma factor_log (hw : 0 < w) (hw3 : w < 3) (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    Real.log (1 - kernel w s p)⁻¹ ≤ w * Real.log (1 - kernel 1 s p)⁻¹ +
      (2 + 9 / (1 - ratio w)) * ((p : ℝ) ^ 2)⁻¹ := by
  let x := kernel w s p
  let y := kernel 1 s p
  have hpp := hp.pos
  have hx : x ≤ ratio w := kernel_prime_le hw hs hp
  have hr := sub_pos.mpr (ratio_lt hw3)
  have h1 : 0 < 1 - x := hr.trans_le (sub_le_sub_left hx _)
  have h2 : 0 < 1 - y := inv_pos.mp (factor_pos zero_lt_one (by norm_num) hs hp)
  have hy : y ≤ Real.log (1 - y)⁻¹ := by
    rw [Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos h2]
  have hps : (p : ℝ) ≤ (p : ℝ) ^ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp.one_lt.le : 1 ≤ (p : ℝ)) hs
  have hxy : x ≤ w * y + 2 * ((p : ℝ) ^ 2)⁻¹ := by
    unfold x y
    rw [kernel_apply _ _ hp.ne_zero, kernel_apply _ _ hp.ne_zero, one_pow, oddOmega_prime hp]
    split
    · rename_i h
      rw [pow_zero]
      refine (one_div_le_one_div_of_le (by positivity) hps).trans
        (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [h]
      norm_num
    · rw [pow_one, ← mul_div_assoc, mul_one]
      exact le_add_of_nonneg_right (by positivity)
  have hx2 : x ^ 2 ≤ 9 / (p : ℝ) ^ 2 := by
    have h : x ≤ 3 / p := by
      unfold x
      rw [kernel_apply _ _ hp.ne_zero]
      exact div_le_div₀ (by norm_num) (prime_weight_le hw3 hp) (by positivity) hps
    simpa only [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using
      pow_le_pow_left₀ (kernel_nonneg hw s p) h 2
  calc
    _ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    _ = x + x ^ 2 / (1 - x) := by field_simp; ring
    _ ≤ (w * Real.log (1 - y)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) +
        (9 / (p : ℝ) ^ 2) / (1 - ratio w) :=
      add_le_add (hxy.trans (add_le_add_left (mul_le_mul_of_nonneg_left hy hw.le) _))
        (div_le_div₀ (by positivity) hx2 hr (sub_le_sub_left hx _))
    _ = _ := by unfold y; ring

lemma euler_bound (hw : 0 < w) (hw3 : w < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → ∀ X : ℕ,
      euler w s X ≤ C * (1 + 1 / (s - 1)) ^ w := by
  let D := 2 + 9 / (1 - ratio w)
  have hr := sub_pos.mpr (ratio_lt hw3)
  have hd : 0 ≤ D := by unfold D; positivity
  let Z := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  refine ⟨Real.exp (D * Z), Real.exp_pos _, ?_⟩
  intro s hs X
  let P := (X + 1).primesBelow
  have hpos {a : ℝ} (ha : 0 < a) (ha3 : a < 3) (p : ℕ) (hp : p ∈ P) :
      0 < (1 - kernel a s p)⁻¹ := factor_pos ha ha3 hs.le (Nat.mem_primesBelow.mp hp).2
  have hwpos : 0 < euler w s X := prod_pos (hpos hw hw3)
  have hupos : 0 < euler 1 s X := prod_pos (hpos zero_lt_one (by norm_num))
  have hz : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ Z :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum P (by intros; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hupos.le (euler_one_le hs X) hw.le) (Real.exp_pos (D * Z)).le)
  apply (Real.log_le_log_iff hwpos (by positivity)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow hupos]
  unfold euler
  rw [Real.log_prod (fun p hp => (hpos hw hw3 p hp).ne'),
    Real.log_prod (fun p hp => (hpos zero_lt_one (by norm_num) p hp).ne'), add_comm]
  have h := sum_le_sum (s := P) fun p hp =>
    factor_log hw hw3 hs.le (Nat.mem_primesBelow.mp hp).2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hd))

lemma harmonic_bound (hw : 0 < w) (hw3 : w < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Icc 1 X, w ^ oddOmega n / (n : ℝ) ≤ C * (1 + Real.log X) ^ w := by
  obtain ⟨C, hc, he⟩ := euler_bound hw hw3
  refine ⟨Real.exp 1 * C * (2 : ℝ) ^ w, by positivity, ?_⟩
  intro X hX
  let L := 1 + Real.log X
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hlp := zero_lt_one.trans_le hl
  let s := 1 + L⁻¹
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  have hscale : 1 + 1 / (s - 1) ≤ 2 * L := by
    unfold s
    rw [add_sub_cancel_left, one_div, inv_inv]
    linarith
  have hb (n : ℕ) (hn : n ∈ Icc 1 X) : w ^ oddOmega n / (n : ℝ) ≤ Real.exp 1 * kernel w s n := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hpow : (n : ℝ) ^ L⁻¹ ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, ← div_eq_mul_inv,
        div_le_iff₀ hlp, one_mul]
      exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_Icc.mp hn).2)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow (kernel_nonneg hw s n))
    rw [kernel_apply _ _ hn0.ne', show s = 1 + L⁻¹ from rfl, Real.rpow_add (by positivity),
      Real.rpow_one]
    exact le_of_eq (by field_simp)
  calc
    _ ≤ ∑ n ∈ Icc 1 X, Real.exp 1 * kernel w s n := sum_le_sum hb
    _ ≤ Real.exp 1 * (C * (2 * L) ^ w) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (((sum_kernel_le hw hw3 hs.le X).trans (he s hs X)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by have := sub_pos.mpr hs; positivity)
          hscale hw.le) hc.le)) (Real.exp_pos _).le
    _ = _ := by rw [Real.mul_rpow (by norm_num) hlp.le]; unfold L; ring

end
end PPC.Odd
