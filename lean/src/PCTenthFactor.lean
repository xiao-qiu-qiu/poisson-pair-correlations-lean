import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Basic

/-! Refine a multiplicative collision into a matrix with the prescribed margins. -/

open Finset
namespace PPC.Tenth

private lemma split_dvd {s : Finset (Fin 5)} {a : ℕ} {b : Fin 5 → ℕ}
    (hd : a ∣ ∏ j ∈ s, b j) :
    ∃ f : Fin 5 → ℕ, (∏ j ∈ s, f j) = a ∧ ∀ j ∈ s, f j ∣ b j := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    rw [prod_empty, Nat.dvd_one] at hd
    exact ⟨fun _ => 1, by simp [hd], by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at hd
    obtain ⟨c, d, hc, hd', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨f, hf, hf'⟩ := ih hd'
    refine ⟨fun j => if j = i then c else f j, ?_, ?_⟩
    · rw [prod_insert hi, ← hf]
      simp only [↓reduceIte]
      congr 1
      exact prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_of_not_mem hj hi)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hc
      · simpa only [ne_of_mem_of_not_mem hj hi, ↓reduceIte] using hf' j hj

private lemma rows {s : Finset (Fin 5)} {a b : Fin 5 → ℕ}
    (ha : ∀ i, a i ≠ 0) (he : ∏ i ∈ s, a i = ∏ j, b j) :
    ∃ n : Fin 5 → Fin 5 → ℕ, (∀ i ∈ s, ∏ j, n i j = a i) ∧
      ∀ j, ∏ i ∈ s, n i j = b j := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [prod_empty] at he
    refine ⟨fun _ _ => 1, by simp, fun j => ?_⟩
    rw [prod_empty]
    exact (Nat.dvd_one.mp ((dvd_prod_of_mem b (mem_univ j)).trans he.symm.dvd)).symm
  | @insert i s hi ih =>
    rw [prod_insert hi] at he
    obtain ⟨f, hf, hd⟩ := split_dvd (show a i ∣ ∏ j, b j by rw [← he]; exact dvd_mul_right _ _)
    choose g hg using fun j => hd j (mem_univ j)
    have hrest : ∏ k ∈ s, a k = ∏ j, g j := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (ha i))
      rw [he, ← hf, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => hg j
    obtain ⟨n, hn, hn'⟩ := ih hrest
    refine ⟨fun k => if k = i then f else n k, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simpa using hf
      · simpa only [ne_of_mem_of_not_mem hk hi, ↓reduceIte] using hn k hk
    · intro j
      rw [prod_insert hi, hg j, ← hn' j]
      simp only [↓reduceIte]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      simp only [ne_of_mem_of_not_mem hk hi, ↓reduceIte]

theorem factor_matrix {a b : Fin 5 → ℕ} (ha : ∀ i, a i ≠ 0)
    (he : ∏ i, a i = ∏ j, b j) :
    ∃ n : Fin 5 → Fin 5 → ℕ, (∀ i, ∏ j, n i j = a i) ∧
      (∀ j, ∏ i, n i j = b j) ∧ ∀ i j, n i j ≠ 0 := by
  obtain ⟨n, hr, hc⟩ := rows ha he
  refine ⟨n, fun i => hr i (mem_univ _), hc, fun i j => ?_⟩
  have hn : ∏ k, n i k ≠ 0 := (hr i (mem_univ _)).trans_ne (ha i)
  exact prod_ne_zero_iff.mp hn j (mem_univ _)

end PPC.Tenth
