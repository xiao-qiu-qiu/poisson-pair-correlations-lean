import PCMatrixProjection

/-! Compare the off-matching weight with one of the five projections. -/

open Finset

namespace PPC.DyadicMatrix
noncomputable section

def weight (z : ℝ) (u : Table) : ℝ :=
  ∏ i, ∏ j, (1 + (u i j : ℝ)) ^ (z - 1)

def exponent (z : ℝ) := 5 * (z - 1) / 4

private def offRow (a : ℝ) (σ : Equiv.Perm Idx) (u : Table) (i : Idx) :=
  ∏ j ∈ univ.erase (σ i), (1 + (u i j : ℝ)) ^ a

private theorem offRow_nonneg (a : ℝ) (σ : Equiv.Perm Idx) (u : Table) (i : Idx) :
    0 ≤ offRow a σ u i := prod_nonneg fun _ _ => by positivity

private theorem projWeight_fourth (z : ℝ) (σ : Equiv.Perm Idx) (u : Table) (r : Idx) :
    (projWeight (exponent z) σ r u) ^ 4 =
      (∏ i ∈ univ.erase r, offRow (z - 1) σ u i) ^ 5 := by
  unfold projWeight offRow
  simp_rw [← prod_pow]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have h : 0 ≤ 1 + (u i j : ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h, ← Real.rpow_mul_natCast h]
  congr 1
  unfold exponent
  push_cast
  ring

/-- Delete the row of least off-matching weight. Its fourth power is bounded
by the product of the remaining four rows. -/
private theorem off_le_projection (z : ℝ) (σ : Equiv.Perm Idx) (u : Table) :
    ∃ r, (∏ i, offRow (z - 1) σ u i) ≤ projWeight (exponent z) σ r u := by
  let w := offRow (z - 1) σ u
  obtain ⟨r, hr, hmin⟩ := exists_min_image univ w univ_nonempty
  have hw (i) : 0 ≤ w i := offRow_nonneg _ _ _ _
  have hl : w r ^ 4 ≤ ∏ i ∈ univ.erase r, w i := by
    have h := prod_le_prod₀ (s := univ.erase r) (f := fun _ => w r) (g := w)
      (fun _ _ => hw r) (fun i _ => hmin i (mem_univ i))
    simpa [card_erase_of_mem, Idx] using h
  refine ⟨r, le_of_pow_le_pow_left₀ (n := 4) (by decide) (projWeight_nonneg ..) ?_⟩
  rw [projWeight_fourth, ← prod_erase_mul _ _ hr, mul_pow, pow_succ _ 4]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

private theorem entry_le {z x A Y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (ha : 1 ≤ A) (hy : 0 < Y) (h : Y ≤ A * x) :
    x ^ (z - 1) ≤ A * Y ^ (z - 1) := by
  have ha' := zero_lt_one.trans_le ha
  have hlo : 0 < Y / A := by positivity
  have hle : Y / A ≤ x := (div_le_iff₀ ha').mpr (by rwa [mul_comm])
  calc
    _ ≤ (Y / A) ^ (z - 1) := Real.rpow_le_rpow_of_nonpos hlo hle (by linarith)
    _ = A ^ (1 - z) * Y ^ (z - 1) := by
      rw [Real.div_rpow hy.le ha'.le, div_eq_mul_inv, ← Real.rpow_neg ha'.le,
        neg_sub, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le ha (by linarith : 1 - z ≤ 1)).trans_eq
        (Real.rpow_one A)) (by positivity)

theorem weight_le {z : ℝ} (hz : 0 < z) (hz' : z < 1) {U D : ℕ} {u : Table}
    (hr : ∀ i, ∑ j, u i j ≤ U) (hc : ∀ j, ∑ i, u i j ≤ U) (hd : deficit U u = D) :
    weight z u ≤ (100 * (1 + (D : ℝ)) * (1 + (U : ℝ)) ^ (z - 1)) ^ 5 *
      ∑ σ : Equiv.Perm Idx, ∑ r, projWeight (exponent z) σ r u := by
  obtain ⟨σ, hσ⟩ := exists_matching hr hc
  obtain ⟨r, hproj⟩ := off_le_projection z σ u
  have hdiag (i : Idx) : (1 + (u i (σ i) : ℝ)) ^ (z - 1) ≤
      100 * (1 + (D : ℝ)) * (1 + (U : ℝ)) ^ (z - 1) := by
    apply entry_le hz hz' (by linarith [Nat.cast_nonneg (α := ℝ) D])
      (by positivity)
    rw [← hd]
    exact_mod_cast hσ i
  have he : weight z u = (∏ i, (1 + (u i (σ i) : ℝ)) ^ (z - 1)) *
      ∏ i, offRow (z - 1) σ u i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (mul_prod_erase _ _ (mem_univ (σ i))).symm
  rw [he]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun i _ => offRow_nonneg ..) (by positivity)
  · simpa only [prod_const, card_univ, Idx, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun i _ => by positivity) (fun i _ => hdiag i)
  · have hnn (τ : Equiv.Perm Idx) (k : Idx) := projWeight_nonneg (exponent z) τ k u
    exact hproj.trans ((single_le_sum (fun k _ => hnn σ k) (mem_univ r)).trans
      (single_le_sum (fun τ _ => sum_nonneg (fun k _ => hnn τ k)) (mem_univ σ)))

end
end PPC.DyadicMatrix
