import PCMatrixHall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The sixteen free entries and the ten margins determine the matrix. -/

open Finset

namespace PPC.DyadicMatrix
noncomputable section

variable {U D : ℕ} {u v : Table}

abbrev Cell (σ : Equiv.Perm Idx) (r : Idx) :=
  Σ i : ↥(univ.erase r), ↥(univ.erase (σ i))

private theorem card_cell (σ : Equiv.Perm Idx) (r : Idx) :
    Fintype.card (Cell σ r) = 16 := by
  rw [Fintype.card_sigma]
  simp [card_erase_of_mem, Idx]

def projWeight (p : ℝ) (σ : Equiv.Perm Idx) (r : Idx) (u : Table) :=
  ∏ i ∈ univ.erase r, ∏ j ∈ univ.erase (σ i), (1 + (u i j : ℝ)) ^ p

theorem projWeight_nonneg (p : ℝ) (σ : Equiv.Perm Idx) (r : Idx) (u : Table) :
    0 ≤ projWeight p σ r u :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

private def code (U : ℕ) (σ : Equiv.Perm Idx) (r : Idx) (u : Table) :
    (Idx → ℕ) × (Idx → ℕ) × (Cell σ r → ℕ) :=
  (rowGap U u, colGap U u, fun a => u a.1 a.2)

private theorem recover {f g : Idx → ℕ} (a : Idx)
    (h : ∑ i, f i = ∑ i, g i) (hoff : ∀ i ∈ univ.erase a, f i = g i) : f = g := by
  funext i
  by_cases hi : i = a
  · subst i
    rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ g (mem_univ a),
      sum_congr rfl hoff] at h
    exact Nat.add_left_cancel h
  · exact hoff i (mem_erase.mpr ⟨hi, mem_univ _⟩)

private theorem code_inj (σ : Equiv.Perm Idx) (r : Idx)
    (hu : ∀ i, ∑ j, u i j ≤ U) (hu' : ∀ j, ∑ i, u i j ≤ U)
    (hv : ∀ i, ∑ j, v i j ≤ U) (hv' : ∀ j, ∑ i, v i j ≤ U)
    (he : code U σ r u = code U σ r v) : u = v := by
  obtain ⟨ha, hb, hc⟩ := (show rowGap U u = rowGap U v ∧ colGap U u = colGap U v ∧
      (fun a : Cell σ r => u a.1 a.2) = (fun a : Cell σ r => v a.1 a.2) from by
    simpa only [code, Prod.mk.injEq] using he)
  have hrow (i : Idx) (hi : i ∈ univ.erase r) : u i = v i := by
    apply recover (σ i)
    · have h := congrFun ha i
      unfold rowGap at h
      have := hu i
      have := hv i
      omega
    · exact fun j hj => congrFun hc ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  funext i j
  have hcol : ∑ k, u k j = ∑ k, v k j := by
    have h := congrFun hb j
    unfold colGap at h
    have := hu' j
    have := hv' j
    omega
  exact congrFun (recover r hcol (fun k hk => congrFun (hrow k hk) j)) i

private def vectors (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Fintype.piFinset fun _ : ι => range (n + 1)

private theorem gap_mem {f : Idx → ℕ} (hf : ∑ i, f i = D) : f ∈ vectors Idx D :=
  Fintype.mem_piFinset.mpr fun i => mem_range.mpr <| Nat.lt_succ_of_le <|
    (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hf

theorem projected_sum (p : ℝ) (σ : Equiv.Perm Idx) (r : Idx) (s : Finset Table)
    (hr : ∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) (hc : ∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U)
    (hd : ∀ u ∈ s, deficit U u = D) :
    ∑ u ∈ s, projWeight p σ r u ≤
      (1 + (D : ℝ)) ^ 10 * (∑ n ∈ range (U + 1), (1 + (n : ℝ)) ^ p) ^ 16 := by
  let W (x : Cell σ r → ℕ) := ∏ a, (1 + (x a : ℝ)) ^ p
  let T := vectors Idx D ×ˢ vectors Idx D ×ˢ vectors (Cell σ r) U
  have hw (u : Table) : projWeight p σ r u = W (code U σ r u).2.2 := by
    unfold W code projWeight
    rw [Fintype.prod_sigma, ← prod_coe_sort (univ.erase r)]
    refine prod_congr rfl fun i _ => ?_
    exact (prod_coe_sort (univ.erase (σ i)) (fun j => (1 + (u i j : ℝ)) ^ p)).symm
  calc
    _ ≤ ∑ x ∈ T, W x.2.2 := by
      apply sum_le_sum_of_injOn (code U σ r)
      · exact fun _ hu _ hv => code_inj σ r (hr _ hu) (hc _ hu) (hr _ hv) (hc _ hv)
      · refine image_subset_iff.mpr fun u hu => mem_product.mpr
          ⟨gap_mem ((rowGap_sum (hr u hu)).trans (hd u hu)), mem_product.mpr
            ⟨gap_mem ((colGap_sum (hc u hu)).trans (hd u hu)), Fintype.mem_piFinset.mpr ?_⟩⟩
        intro a
        exact mem_range.mpr <| Nat.lt_succ_of_le <|
          (single_le_sum (f := u a.1) (fun _ _ => Nat.zero_le _) (mem_univ a.2.val)).trans
            (hr u hu a.1)
      · exact fun u _ => (hw u).le
      · exact fun _ _ _ => prod_nonneg fun _ _ => by positivity
    _ = _ := by
      unfold T W vectors
      rw [sum_product]
      simp_rw [sum_product, sum_prod_piFinset _ (fun (_ : Cell σ r) (n : ℕ) => (1 + (n : ℝ)) ^ p)]
      simp only [prod_const, card_univ, card_cell, sum_const, Fintype.card_piFinset_const,
        card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      change ((D : ℝ) + 1) ^ 5 * (((D : ℝ) + 1) ^ 5 *
        (∑ n ∈ range (U + 1), (1 + (n : ℝ)) ^ p) ^ 16) = _
      ring

end
end PPC.DyadicMatrix
