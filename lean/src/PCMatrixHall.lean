import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! Matching large entries of a five by five matrix with bounded margins. -/

open Finset

namespace PPC.DyadicMatrix

abbrev Idx := Fin 5
abbrev Table := Idx → Idx → ℕ

def deficit (U : ℕ) (u : Table) := 5 * U - ∑ i, ∑ j, u i j

def rowGap (U : ℕ) (u : Table) (i : Idx) := U - ∑ j, u i j

def colGap (U : ℕ) (u : Table) (j : Idx) := U - ∑ i, u i j

variable {U : ℕ} {u : Table}

theorem total_le (hr : ∀ i, ∑ j, u i j ≤ U) : ∑ i, ∑ j, u i j ≤ 5 * U := by
  simpa [Idx] using sum_le_sum (s := univ) (fun i _ => hr i)

theorem rowGap_sum (hr : ∀ i, ∑ j, u i j ≤ U) : ∑ i, rowGap U u i = deficit U u := by
  unfold rowGap deficit
  rw [sum_tsub_distrib _ (fun i _ => hr i)]
  simp [Idx]

theorem colGap_sum (hc : ∀ j, ∑ i, u i j ≤ U) : ∑ j, colGap U u j = deficit U u := by
  unfold colGap deficit
  rw [sum_tsub_distrib _ (fun j _ => hc j), sum_comm (f := fun j i => u i j)]
  simp [Idx]

private def large (U : ℕ) (u : Table) (i : Idx) : Finset Idx :=
  univ.filter fun j => U ≤ 100 * u i j

private theorem hall (hr : ∀ i, ∑ j, u i j ≤ U) (hc : ∀ j, ∑ i, u i j ≤ U)
    (hU : 0 < U) (hD : 4 * deficit U u ≤ U) (s : Finset Idx) :
    s.card ≤ (s.biUnion (large U u)).card := by
  let t := s.biUnion (large U u)
  have hs : s.card ≤ 5 := by simpa [Idx] using card_le_univ s
  have hlow : s.card * U ≤ deficit U u + ∑ i ∈ s, ∑ j, u i j := calc
    _ = ∑ i ∈ s, (rowGap U u i + ∑ j, u i j) := by
      simp [rowGap, Nat.sub_add_cancel (hr _)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← rowGap_sum hr]
      exact Nat.add_le_add_right (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _
  have hcol (j : Idx) : ∑ i ∈ s, u i j ≤ (if j ∈ t then U else 0) + 5 * (U / 100) := by
    split
    · exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
        ((hc j).trans (Nat.le_add_right _ _))
    · rename_i hj
      have hsmall (i) (hi : i ∈ s) : u i j ≤ U / 100 := by
        have h : ¬ U ≤ 100 * u i j := fun h =>
          hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
        omega
      rw [zero_add]
      exact (sum_le_sum hsmall).trans (by simpa using Nat.mul_le_mul_right (U / 100) hs)
  have hu : ∑ i ∈ s, ∑ j, u i j ≤ t.card * U + 25 * (U / 100) := by
    rw [sum_comm]
    refine (sum_le_sum (fun j _ => hcol j)).trans ?_
    rw [sum_add_distrib, ← sum_filter]
    simp [Idx, ← mul_assoc]
  by_contra! h
  have hcard : (t.card + 1) * U ≤ s.card * U := Nat.mul_le_mul_right U h
  rw [Nat.add_mul, one_mul] at hcard
  omega

/-- The extra factor `1 + D` makes the same estimate valid for large deficits. -/
theorem exists_matching (hr : ∀ i, ∑ j, u i j ≤ U) (hc : ∀ j, ∑ i, u i j ≤ U) :
    ∃ σ : Equiv.Perm Idx, ∀ i, 1 + U ≤ 100 * (1 + deficit U u) * (1 + u i (σ i)) := by
  by_cases hsmall : 0 < U ∧ 4 * deficit U u ≤ U
  · obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' (large U u)).mp
      (hall hr hc hsmall.1 hsmall.2)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => ?_⟩
    have hi := (mem_filter.mp (hm i)).2
    exact le_trans (by omega : 1 + U ≤ 100 * (1 + u i (f i)))
      (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * (1 + deficit U u)))
  · exact ⟨Equiv.refl _, fun i => le_trans (by omega : 1 + U ≤ 100 * (1 + deficit U u))
      (Nat.le_mul_of_pos_right _ (by omega))⟩

end PPC.DyadicMatrix
