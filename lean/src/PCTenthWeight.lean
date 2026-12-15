import PCTenthCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Apply the odd-prime estimate independently to all twenty-five cells. -/

open Real Finset
namespace PPC.Tenth
noncomputable section

def OddBound (z : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
    ∑ n ∈ Icc 1 X, z ^ oddOmega n ≤ K * X * (1 + log X) ^ (z - 1)

def MatrixBound (z : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (U : ℕ) (s : Finset Grid),
    (∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) → (∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U) →
    ∑ u ∈ s, (2 : ℝ) ^ (∑ i, ∑ j, u i j) *
      (∏ i, ∏ j, (1 + (u i j : ℝ)) ^ (z - 1)) ≤
        K * ((2 : ℝ) ^ U) ^ 5 * (1 + (U : ℝ)) ^ (25 * z - 9)

private lemma cell_estimate {z : ℝ} (hz : z < 1) (h : OddBound z) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℕ, ∑ n ∈ cell u, z ^ oddOmega n ≤
      C * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (z - 1) := by
  obtain ⟨K, hK, h⟩ := h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * K * log 2 ^ (z - 1), by positivity, fun u => ?_⟩
  have hpow := h (2 ^ (u + 1)) (Nat.one_le_pow _ _ (by decide))
  unfold cell
  refine hpow.trans ?_
  push_cast
  rw [Real.log_pow]
  push_cast
  calc
    _ ≤ K * 2 ^ (u + 1) * (log 2 * (1 + (u : ℝ))) ^ (z - 1) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) (by linarith) (sub_nonpos.mpr hz.le)) (by positivity)
    _ = _ := by rw [Real.mul_rpow h2.le (by positivity), pow_succ]; ring

private lemma factor_sum (z : ℝ) (u : Grid) :
    ∑ n ∈ matrices u, weight z n =
      ∏ i, ∏ j, ∑ a ∈ cell (u i j), z ^ oddOmega a := by
  unfold matrices weight
  rw [← prod_univ_sum (fun i => Fintype.piFinset fun j => cell (u i j))
    (fun _ row => ∏ j, z ^ oddOmega (row j))]
  refine prod_congr rfl fun i _ => ?_
  exact (prod_univ_sum (fun j => cell (u i j)) (fun _ a => z ^ oddOmega a)).symm

private lemma matrix_weight {z C : ℝ} (hz : 0 < z)
    (h : ∀ u : ℕ, ∑ n ∈ cell u, z ^ oddOmega n ≤
      C * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (z - 1)) (u : Grid) :
    ∑ n ∈ matrices u, weight z n ≤
      C ^ 25 * (2 ^ (∑ i, ∑ j, u i j) * (∏ i, ∏ j, (1 + (u i j : ℝ)) ^ (z - 1))) := by
  rw [factor_sum]
  calc
    _ ≤ ∏ i, ∏ j, C * (2 : ℝ) ^ (u i j) * (1 + (u i j : ℝ)) ^ (z - 1) := by
      refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => sum_nonneg fun _ _ => by positivity)
        fun i _ => prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => by positivity) fun j _ => ?_
      exact h (u i j)
    _ = _ := by
      simp only [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
      ring

theorem dyadic_moment {z : ℝ} (hz : 0 < z) (hz' : z < 1) (ho : OddBound z)
    (hm : MatrixBound z) (c : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      Stein.F10 (good c X) * (1 + log X) ^ (5 * c * log z) ≤
        K * ((2 : ℝ) ^ Nat.log 2 X) ^ 5 * (1 + (Nat.log 2 X : ℝ)) ^ (25 * z - 9) := by
  obtain ⟨C, hC, he⟩ := cell_estimate hz' ho
  obtain ⟨K, hK, hm⟩ := hm
  refine ⟨C ^ 25 * K, by positivity, fun X => ?_⟩
  obtain ⟨s, hr, hc, hcover⟩ := weighted_cover (c := c) hz hz' X
  refine hcover.trans ((sum_le_sum (s := s) fun u _ => matrix_weight hz he u).trans ?_)
  rw [← mul_sum, mul_assoc (C ^ 25) K, mul_assoc (C ^ 25)]
  exact mul_le_mul_of_nonneg_left (hm _ s hr hc) (by positivity)

end
end PPC.Tenth
