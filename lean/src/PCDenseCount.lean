import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Primitive pairs in an arbitrary positive integer rectangle. -/

open Finset
namespace PPC

private lemma inv_square_sum (U : ℕ) :
    ∑ k ∈ Icc 2 U, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 3 / 4 := by
  by_cases hu : U < 2
  · rw [Icc_eq_empty_of_lt hu, sum_empty]
    norm_num
  suffices (∑ k ∈ Icc 2 U, (1 : ℝ) / (k : ℝ) ^ 2) + 1 / U ≤ 3 / 4 from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction U, le_of_not_gt hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hi : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, sum_insert (by simp)]
    push_cast
    have h : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 + 1 / (n + 1 : ℝ) ≤ 1 / n := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      field_simp
      nlinarith
    linarith only [ih (not_lt.mpr hn), h]

private lemma multiple_count (N k : ℕ) : #{n ∈ Icc 1 N | k ∣ n} = N / k := by
  rw [← Nat.card_multiples']
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem_range]
  omega

/-- The undivided estimate keeps the full quarter even for small rectangles. -/
theorem four_mul_coprime_pairs_card (U V : ℕ) :
    U * V ≤ 4 * ((Icc 1 U ×ˢ Icc 1 V).filter (fun p => Nat.Coprime p.1 p.2)).card := by
  let R := Icc 1 U ×ˢ Icc 1 V
  let bad := R.filter fun p => ¬ Nat.Coprime p.1 p.2
  let g (p : ℕ × ℕ) := Nat.gcd p.1 p.2
  have hm : ∀ p ∈ bad, g p ∈ Icc 2 U := by
    intro p hp
    obtain ⟨hr, hc⟩ := mem_filter.mp hp
    obtain ⟨h1, hu⟩ := mem_Icc.mp (mem_product.mp hr).1
    have hpos : 0 < g p := Nat.gcd_pos_of_pos_left _ h1
    have hne : g p ≠ 1 := hc
    exact mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd h1 (Nat.gcd_dvd_left _ _)).trans hu⟩
  have hbad : (bad.card : ℝ) ≤ (U : ℝ) * V * (3 / 4) := by
    rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_square_sum U)
      (by positivity : 0 ≤ (U : ℝ) * V))
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hk).1
    have hsub : (bad.filter fun p => g p = k) ⊆
        ((Icc 1 U).filter fun n => k ∣ n) ×ˢ ((Icc 1 V).filter fun n => k ∣ n) := by
      intro p hp
      obtain ⟨hb, rfl⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hb).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hu, Nat.gcd_dvd_left _ _⟩,
        mem_filter.mpr ⟨hv, Nat.gcd_dvd_right _ _⟩⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_product, multiple_count, multiple_count, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity)]
    have h := Nat.mul_le_mul (Nat.div_mul_le_self U k) (Nat.div_mul_le_self V k)
    rw [mul_mul_mul_comm, ← sq] at h
    exact_mod_cast h
  have hc := card_filter_add_card_filter_not (s := R) (fun p => Nat.Coprime p.1 p.2)
  have hr : R.card = U * V := by simp [R, Nat.card_Icc]
  have hnat : 4 * bad.card ≤ 3 * (U * V) := by
    have : 4 * (bad.card : ℝ) ≤ 3 * (U * (V : ℝ)) := by linarith
    exact_mod_cast this
  change U * V ≤ 4 * (R.filter fun p => Nat.Coprime p.1 p.2).card
  unfold bad at hnat
  omega

theorem coprime_pairs_card (U V : ℕ) :
    ((Icc 1 U ×ˢ Icc 1 V).filter (fun p => Nat.Coprime p.1 p.2)).card ≥ U * V / 4 := by
  have := four_mul_coprime_pairs_card U V
  omega

end PPC
