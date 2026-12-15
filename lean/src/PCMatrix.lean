import PCMatrixLayer
import Mathlib.Analysis.SpecificLimits.Normed

/-! The dyadic matrix estimate for the scalar tenth moment. -/

open Finset

namespace PPC
noncomputable section

namespace DyadicMatrix

def loss (D : ℕ) : ℝ := (1 + (D : ℝ)) ^ 15 * (1 / 2 : ℝ) ^ D

private theorem loss_summable : Summable loss := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 15
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  refine (((summable_nat_add_iff 1).mpr h).mul_left 2).congr fun n => ?_
  unfold loss
  rw [Nat.cast_add, Nat.cast_one, pow_succ _ n, add_comm (n : ℝ) 1]
  ring

theorem loss_sum_pos : 0 < ∑' D, loss D := by
  have h := loss_summable.sum_le_tsum {0} (fun D _ => by unfold loss; positivity)
  exact lt_of_lt_of_le (by simp [loss]) h

theorem loss_sum_le (t : Finset ℕ) : ∑ D ∈ t, loss D ≤ ∑' D, loss D :=
  loss_summable.sum_le_tsum t (fun D _ => by unfold loss; positivity)

theorem weighted_layer {z : ℝ} (hz : 1 / 5 < z) (hz' : z < 1) {U D : ℕ} (s : Finset Table)
    (hr : ∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) (hc : ∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U)
    (hd : ∀ u ∈ s, deficit U u = D) :
    ∑ u ∈ s, (2 : ℝ) ^ (∑ i, ∑ j, u i j) * weight z u ≤
      loss D * (layerConstant z * ((2 : ℝ) ^ U) ^ 5 * (1 + (U : ℝ)) ^ (25 * z - 9)) := by
  have hp (u) (hu : u ∈ s) :
      (2 : ℝ) ^ (∑ i, ∑ j, u i j) = ((2 : ℝ) ^ U) ^ 5 * (1 / 2 : ℝ) ^ D := by
    rw [← pow_mul, mul_comm U, one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity),
      ← pow_add, ← hd u hu, deficit, Nat.add_sub_of_le (total_le (hr u hu))]
  calc
    _ = (((2 : ℝ) ^ U) ^ 5 * (1 / 2 : ℝ) ^ D) * ∑ u ∈ s, weight z u := by
      rw [mul_sum]
      exact sum_congr rfl fun u hu => by rw [hp u hu]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (layer_bound hz hz' s hr hc hd)
      (by positivity : 0 ≤ ((2 : ℝ) ^ U) ^ 5 * (1 / 2 : ℝ) ^ D)).trans_eq (by
        unfold loss
        ac_rfl)

end DyadicMatrix

open DyadicMatrix

/-- Sum over any finite collection of five by five nonnegative integer matrices
whose row sums and column sums are bounded by `U`. -/
theorem matrix_dyadic_bound {z : ℝ} (hz : 1 / 5 < z) (hz' : z < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : ℕ) (s : Finset (Fin 5 → Fin 5 → ℕ)),
      (∀ u ∈ s, ∀ i, ∑ j, u i j ≤ U) →
      (∀ u ∈ s, ∀ j, ∑ i, u i j ≤ U) →
      (∑ u ∈ s, (2 : ℝ) ^ (∑ i, ∑ j, u i j) *
        (∏ i, ∏ j, (1 + (u i j : ℝ)) ^ (z - 1))) ≤
          K * ((2 : ℝ) ^ U) ^ 5 * (1 + (U : ℝ)) ^ (25 * z - 9) := by
  have hK := layerConstant_pos hz
  refine ⟨(∑' D, loss D) * layerConstant z, mul_pos loss_sum_pos hK, ?_⟩
  intro U s hr hc
  let t := s.image (deficit U)
  let B := layerConstant z * ((2 : ℝ) ^ U) ^ 5 * (1 + (U : ℝ)) ^ (25 * z - 9)
  have hm : ∀ u ∈ s, deficit U u ∈ t := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ D ∈ t, loss D * B := by
      refine sum_le_sum fun D _ => weighted_layer hz hz' _ ?_ ?_ ?_
      · exact fun u hu => hr u (mem_filter.mp hu).1
      · exact fun u hu => hc u (mem_filter.mp hu).1
      · exact fun _ hu => (mem_filter.mp hu).2
    _ ≤ (∑' D, loss D) * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (loss_sum_le t) (by unfold B; positivity)
    _ = _ := by unfold B; simp only [mul_assoc]

end
end PPC
