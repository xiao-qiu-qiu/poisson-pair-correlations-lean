import PCTwinAverage

/-! A two-strip overlap bound via translations in the common kernel of the main rows. -/

open MeasureTheory
namespace PPC
noncomputable section

variable {h k h' k' : ℕ} {r s r' s' : ℝ}

namespace Twin

/-- For `g = h A + h' B`, the vector `(-(k A + k' B), g)` maps to `(B d, -A d)`.
Acting on a `d`-torsion point therefore preserves both main rows. -/
private theorem kernel_shift (hh : 0 < h) (hd : 0 < twinDet h k h' k') (t : Circle) :
    ∃ u : Torus 2, h • u 0 + k • u 1 = 0 ∧ h' • u 0 + k' • u 1 = 0 ∧
      ‖t - u 1‖ ≤ (h.gcd h' : ℝ) / twinDet h k h' k' := by
  let d := (h' : ℤ) * k - (h : ℤ) * k'
  have hd0 : d ≠ 0 := Int.natAbs_pos.mp hd
  obtain ⟨w, hw, he⟩ := grid_approx hd0 (Nat.gcd_pos_of_pos_left h' hh) t
  let c := -((k : ℤ) * h.gcdA h' + (k' : ℤ) * h.gcdB h')
  refine ⟨![c • w, h.gcd h' • w], ?_, ?_, he⟩
  · change h • (c • w) + k • (h.gcd h' • w) = 0
    have h1 : (h : ℤ) * c + (k : ℤ) * h.gcd h' = h.gcdB h' * d := by
      rw [Nat.gcd_eq_gcd_ab]
      dsimp only [c, d]
      ring
    simp only [← natCast_zsmul, ← mul_smul, ← add_smul, h1]
    rw [mul_smul, hw, smul_zero]
  · change h' • (c • w) + k' • (h.gcd h' • w) = 0
    have h2 : (h' : ℤ) * c + (k' : ℤ) * h.gcd h' = -h.gcdA h' * d := by
      rw [Nat.gcd_eq_gcd_ab]
      dsimp only [c, d]
      ring
    simp only [← natCast_zsmul, ← mul_smul, ← add_smul, h2]
    rw [mul_smul, hw, smul_zero]

private theorem main_fixed {u : Torus 2} (hu : h • u 0 + k • u 1 = 0)
    (x : Torus 2) (hx : ‖h • (x + u) 0 + k • (x + u) 1‖ < r) :
    ‖h • x 0 + k • x 1‖ < r := by
  rw [Pi.add_apply, Pi.add_apply, smul_add, smul_add, add_add_add_comm, hu, add_zero] at hx
  exact hx

private theorem strip_thicken {x t u : Circle} {ε : ℝ} (he : ‖t - u‖ ≤ ε)
    (hx : ‖k • (x + u)‖ < s) : x + t ∈ strip k (s + k * ε) := by
  change ‖k • (x + t)‖ < s + k * ε
  rw [show x + t = (x + u) + (t - u) by abel, smul_add]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hx
    (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left he (by positivity))))

end Twin
open Twin

theorem twin_inter_le_fine (hh : 0 < h) (hk : 0 < k) (hh' : 0 < h') (hk' : 0 < k')
    (hd : 0 < twinDet h k h' k')
    (hr : 0 < r) (hr2 : r < 1 / 2) (hr' : 0 < r') (hr2' : r' < 1 / 2)
    (hs : 0 < s) (hs2 : s < 1 / 2) (hs' : 0 < s') (hs2' : s' < 1 / 2) :
    volume.real (twin h k r s ∩ twin h' k' r' s') ≤
      4 * r * r' * (4 * s * s' + 2 / (height ((k : ℚ) / k') : ℝ) +
        8 * ((k : ℝ) + k') * h.gcd h' / twinDet h k h' k') := by
  let ε := (h.gcd h' : ℝ) / twinDet h k h' k'
  have hε : 0 < ε := div_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right h hh'))
    (Nat.cast_pos.mpr hd)
  have hA := (twin_measurable h k r s).inter (twin_measurable h' k' r' s')
  have hB := main_measurable h k h' k' r r'
  have hC := (strip_measurable k (s + k * ε)).inter (strip_measurable k' (s' + k' * ε))
  refine (translate_bound hA hB hC (p := fun α => α 1) (by fun_prop) ?_).trans ?_
  · intro t
    obtain ⟨u, h1, h2, he⟩ := kernel_shift hh hd t
    refine ⟨u, fun x hx => ⟨⟨main_fixed h1 x hx.1.1, main_fixed h2 x hx.2.1⟩,
      strip_thicken he hx.1.2, strip_thicken he hx.2.2⟩⟩
  · rw [main_volume hd hr hr2 hr' hr2']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (strip_pair hk hk' hs hs2 hs' hs2' hε.le).trans ?_
    apply add_le_add_right
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (by positivity)) hε.le

end
end PPC
