import PCTwin
import PCVariance
import PCDetDefs

/-! Covariance of nonparallel twin strips with the capped determinant weight. -/

open MeasureTheory
namespace PPC

theorem twin_cov_le {p q : ℕ × ℕ} {r s r' s' : ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hq1 : 0 < q.1) (hq2 : 0 < q.2)
    (hd : detAbs p q ≠ 0)
    (hr : 0 < r) (hr2 : r < 1 / 2) (hr' : 0 < r') (hr2' : r' < 1 / 2)
    (hs : 0 < s) (hs2 : s < 1 / 2) (hs' : 0 < s') (hs2' : s' < 1 / 2) :
    cov volume (twin p.1 p.2 r s) (twin q.1 q.2 r' s') ≤ 32 * r * r' * detWeight p q := by
  have hd' : 0 < twinDet p.1 p.2 q.1 q.2 :=
    Int.natAbs_pos.mpr (fun he => hd (by rw [detAbs, he, abs_zero]))
  have he : (twinDet p.1 p.2 q.1 q.2 : ℝ) = (detAbs p q : ℝ) := by
    rw [twinDet, Nat.cast_natAbs, detAbs]
  rw [cov, twin_volume hp1 hp2 hr hr2 hs hs2, twin_volume hq1 hq2 hr' hr2' hs' hs2',
    detWeight, ite_eq_right hd, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · refine (sub_le_self _ (by positivity)).trans ?_
    refine (twin_inter_le hd' hr hr2 hr' hr2').trans ?_
    rw [mul_one]
    gcongr
    norm_num
  · have hf := twin_inter_le_fine hp1 hp2 hq1 hq2 hd' hr hr2 hr' hr2' hs hs2 hs' hs2'
    rw [he] at hf
    have hH : 0 ≤ r * r' * (height ((p.2 : ℚ) / q.2) : ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv] at hf hH ⊢
    linarith only [hf, hH]

end PPC
