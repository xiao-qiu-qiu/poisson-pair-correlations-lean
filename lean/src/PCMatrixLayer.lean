import PCMatrixWeight
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The weight of one layer of fixed total deficit. -/

open Finset MeasureTheory

namespace PPC.DyadicMatrix
noncomputable section

private theorem sum_entry {p : ℝ} (hp : -1 < p) (hp' : p ≤ 0) (U : ℕ) :
    ∑ n ∈ range (U + 1), (1 + (n : ℝ)) ^ p ≤
      (1 + (U : ℝ)) ^ (p + 1) / (p + 1) := by
  have hm : AntitoneOn (fun x : ℝ => x ^ p) (Set.Ioc 0 (0 + ((U + 1 : ℕ) : ℝ))) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy hp'
  have hi : IntegrableOn (fun x : ℝ => x ^ p) (Set.Icc 0 (0 + ((U + 1 : ℕ) : ℝ))) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have h := hm.sum_le_integral_of_integrableOn hi
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero] at h
  simpa only [Nat.cast_add, Nat.cast_one, zero_add, add_comm (1 : ℝ)] using h

def layerConstant (z : ℝ) : ℝ := 100 ^ 5 * 600 / (exponent z + 1) ^ 16

theorem layerConstant_pos {z : ℝ} (hz : 1 / 5 < z) : 0 < layerConstant z := by
  have : 0 < exponent z + 1 := by unfold exponent; linarith
  unfold layerConstant
  positivity

private theorem combine {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    (100 * y * x ^ (z - 1)) ^ 5 *
      (600 * (y ^ 10 * (x ^ (exponent z + 1) / (exponent z + 1)) ^ 16)) =
      layerConstant z * y ^ 15 * x ^ (25 * z - 9) := by
  have he : (z - 1) * ((5 : ℕ) : ℝ) + (exponent z + 1) * ((16 : ℕ) : ℝ) = 25 * z - 9 := by
    unfold exponent
    push_cast
    ring
  rw [← he, Real.rpow_add hx ((z - 1) * ((5 : ℕ) : ℝ)) _,
    Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le]
  unfold layerConstant
  rw [div_pow]
  ring

private theorem sum_projections {U D : ℕ} (s : Finset Table)
    (hr : ∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) (hc : ∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U)
    (hd : ∀ u ∈ s, deficit U u = D) (p : ℝ) (hp : -1 < p) (hp' : p ≤ 0) :
    (∑ u ∈ s, ∑ σ : Equiv.Perm Idx, ∑ r, projWeight p σ r u) ≤
      600 * ((1 + (D : ℝ)) ^ 10 * ((1 + (U : ℝ)) ^ (p + 1) / (p + 1)) ^ 16) := by
  let B := (1 + (D : ℝ)) ^ 10 * ((1 + (U : ℝ)) ^ (p + 1) / (p + 1)) ^ 16
  have h (σ : Equiv.Perm Idx) (r : Idx) : ∑ u ∈ s, projWeight p σ r u ≤ B := by
    refine (projected_sum p σ r s hr hc hd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_entry hp hp' U) 16
  rw [sum_comm]
  calc
    _ ≤ ∑ _σ : Equiv.Perm Idx, ∑ _r : Idx, B := by
      refine sum_le_sum fun σ _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun r _ => h σ r
    _ = 600 * B := by
      rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_perm, nsmul_eq_mul,
        nsmul_eq_mul, ← mul_assoc]
      norm_num [Idx, Nat.factorial]

theorem layer_bound {z : ℝ} (hz : 1 / 5 < z) (hz' : z < 1) {U D : ℕ} (s : Finset Table)
    (hr : ∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) (hc : ∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U)
    (hd : ∀ u ∈ s, deficit U u = D) :
    ∑ u ∈ s, weight z u ≤ layerConstant z * (1 + (D : ℝ)) ^ 15 *
      (1 + (U : ℝ)) ^ (25 * z - 9) := by
  have hp : -1 < exponent z := by unfold exponent; linarith
  have hp' : exponent z ≤ 0 := by unfold exponent; linarith
  refine (sum_le_sum fun u hu => weight_le (by linarith : 0 < z) hz' (hr u hu) (hc u hu)
    (hd u hu)).trans ?_
  rw [← mul_sum, ← combine (by positivity : 0 < 1 + (U : ℝ))]
  exact mul_le_mul_of_nonneg_left (sum_projections s hr hc hd _ hp hp') (by positivity)

end
end PPC.DyadicMatrix
