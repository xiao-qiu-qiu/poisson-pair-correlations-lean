import PCTenthWeight
import PCOdd
import PCMatrix

/-! Restricted scalar tenth moment for the good frequencies in §5. -/

open Real
namespace PPC

private lemma dyadic_log_le {X : ℕ} (hX : 1 ≤ X) :
    1 + (Nat.log 2 X : ℝ) ≤ (log 2)⁻¹ * (1 + log X) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  rw [le_inv_mul_iff₀ h2]
  linarith

/-- The choice `z = c / 5` yields the restricted tenth moment of §5.
Only the odd-prime mean value and the weighted table estimate are required. -/
theorem F10_good_of_bounds {c : ℝ} (hc : Real.exp 1 < c) (hc' : c < 3)
    (ho : Tenth.OddBound (c / 5)) (hm : Tenth.MatrixBound (c / 5)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      Stein.F10 (good c X) ≤ K * (X : ℝ) ^ 5 *
        (1 + log X) ^ (25 * (c / 5) - 9 - 5 * c * log (c / 5)) := by
  let z := c / 5
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc2 : 2 < c := by linarith [Real.add_one_le_exp 1]
  have hz : 0 < z := by unfold z; linarith
  have hz' : z < 1 := by unfold z; linarith
  have he : 0 ≤ 25 * z - 9 := by unfold z; linarith
  obtain ⟨D, hD, h⟩ := Tenth.dyadic_moment hz hz' ho hm c
  refine ⟨D * ((log 2)⁻¹ ^ (25 * z - 9)), by positivity, fun X hX => ?_⟩
  have hL : 0 < 1 + log X := add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)
  have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  rw [Real.rpow_sub hL, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine (h X).trans ?_
  calc
    _ ≤ D * (X : ℝ) ^ 5 * ((log 2)⁻¹ * (1 + log X)) ^ (25 * z - 9) := by
      have hl := dyadic_log_le hX
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hL.le]
      unfold z
      ring

/-- Restricted tenth moment with both analytic estimates instantiated. -/
theorem F10_good {c : ℝ} (hc : Real.exp 1 < c) (hc' : c < 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      Stein.F10 (good c X) ≤ K * (X : ℝ) ^ 5 *
        (1 + log X) ^ (25 * (c / 5) - 9 - 5 * c * log (c / 5)) := by
  have hc2 : 2 < c := by linarith [Real.add_one_le_exp 1]
  exact F10_good_of_bounds hc hc'
    (oddOmega_mean (c / 5) (by linarith) (by linarith))
    (matrix_dyadic_bound (z := c / 5) (by linarith) (by linarith))

end PPC
