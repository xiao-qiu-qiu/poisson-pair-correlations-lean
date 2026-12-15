import PCArc
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Twin strips and the joint Haar law of two independent rows. -/

open MeasureTheory
namespace PPC
noncomputable section

def twin (h k : ℕ) (r s : ℝ) : Set (Torus 2) :=
  {α | ‖h • α 0 + k • α 1‖ < r ∧ ‖k • α 1‖ < s}

def twinDet (h k h' k' : ℕ) : ℕ :=
  ((h' : ℤ) * k - (h : ℤ) * k').natAbs

theorem twin_measurable (h k : ℕ) (r s : ℝ) : MeasurableSet (twin h k r s) := by
  exact (isOpen_lt (by fun_prop : Continuous fun α : Torus 2 => ‖h • α 0 + k • α 1‖)
    continuous_const).measurableSet.inter
    (isOpen_lt (by fun_prop : Continuous fun α : Torus 2 => ‖k • α 1‖)
      continuous_const).measurableSet

namespace Twin

def main (h k h' k' : ℕ) (r r' : ℝ) : Set (Torus 2) :=
  {α | ‖h • α 0 + k • α 1‖ < r ∧ ‖h' • α 0 + k' • α 1‖ < r'}

theorem main_measurable (h k h' k' : ℕ) (r r' : ℝ) :
    MeasurableSet (main h k h' k' r r') :=
  (isOpen_lt (by fun_prop : Continuous fun α : Torus 2 => ‖h • α 0 + k • α 1‖)
    continuous_const).measurableSet.inter
    (isOpen_lt (by fun_prop : Continuous fun α : Torus 2 => ‖h' • α 0 + k' • α 1‖)
      continuous_const).measurableSet

private def rows (h k h' k' : ℕ) : Torus 2 →+ Circle × Circle where
  toFun α := (h • α 0 + k • α 1, h' • α 0 + k' • α 1)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Pi.add_apply, smul_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

variable {h k h' k' : ℕ} {r s r' s' : ℝ}

private theorem rows_surjective (hd : 0 < twinDet h k h' k') :
    Function.Surjective (rows h k h' k') := by
  let d := (h' : ℤ) * k - (h : ℤ) * k'
  have hd0 : d ≠ 0 := Int.natAbs_pos.mp hd
  rintro ⟨x, y⟩
  let u := DivisibleBy.div x d
  let v := DivisibleBy.div y d
  have hu : d • u = x := DivisibleBy.div_cancel x hd0
  have hv : d • v = y := DivisibleBy.div_cancel y hd0
  refine ⟨![k • v - k' • u, h' • u - h • v], ?_⟩
  apply Prod.ext
  · change h • (k • v - k' • u) + k • (h' • u - h • v) = x
    rw [← hu]
    simp only [d, ← natCast_zsmul, smul_sub, sub_smul, ← mul_smul, mul_comm (k : ℤ)]
    abel
  · change h' • (k • v - k' • u) + k' • (h' • u - h • v) = y
    rw [← hv]
    simp only [d, ← natCast_zsmul, smul_sub, sub_smul, ← mul_smul, mul_comm (k' : ℤ)]
    abel

theorem main_volume (hd : 0 < twinDet h k h' k')
    (hr : 0 < r) (hr2 : r < 1 / 2) (hr' : 0 < r') (hr2' : r' < 1 / 2) :
    volume.real (main h k h' k' r r') = 4 * r * r' := by
  have hp : MeasurePreserving (rows h k h' k') volume (volume.prod volume) :=
    AddMonoidHom.measurePreserving (f := rows h k h' k')
      (by change Continuous fun α : Torus 2 =>
            (h • α 0 + k • α 1, h' • α 0 + k' • α 1)
          fun_prop)
      (rows_surjective hd) (by rw [measure_univ, measure_univ])
  have he : main h k h' k' r r' =
      rows h k h' k' ⁻¹' (arc 1 0 r ×ˢ arc 1 0 r') := by
    ext α
    simp [main, rows, arc]
  rw [he, hp.measureReal_preimage
    ((arc_measurable _ _ _).prod (arc_measurable _ _ _)).nullMeasurableSet,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, arc_volume one_ne_zero 0 hr hr2, arc_volume one_ne_zero 0 hr' hr2']
  ring

end Twin

variable {h k h' k' : ℕ} {r s r' s' : ℝ}

theorem twin_volume (hh : 0 < h) (hk : 0 < k)
    (hr : 0 < r) (hr2 : r < 1 / 2) (hs : 0 < s) (hs2 : s < 1 / 2) :
    volume.real (twin h k r s) = 4 * r * s := by
  have hd : 0 < twinDet h k 0 k := by
    simp [twinDet, hh.ne', hk.ne']
  simpa only [Twin.main, zero_smul, zero_add, twin] using
    Twin.main_volume hd hr hr2 hs hs2

theorem twin_inter_le (hd : 0 < twinDet h k h' k')
    (hr : 0 < r) (hr2 : r < 1 / 2) (hr' : 0 < r') (hr2' : r' < 1 / 2) :
    volume.real (twin h k r s ∩ twin h' k' r' s') ≤ 4 * r * r' := by
  rw [← Twin.main_volume hd hr hr2 hr' hr2']
  exact measureReal_mono (fun _ hα => ⟨hα.1.1, hα.2.1⟩)

end
end PPC
