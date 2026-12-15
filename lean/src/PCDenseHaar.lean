import PCStripGeometry
import Mathlib.Tactic.Abel

/-! Joint Haar measure of two non-proportional integer forms, following `DSTorus`. -/

open Finset MeasureTheory
namespace PPC.Dense
noncomputable section

variable {d : ℕ}

def coeff (v : Fin d → ℕ) : Fin d → ℤ := fun i => v i

def primitive (v : Fin (d + 2) → ℕ) : Prop :=
  0 < v 0 ∧ Nat.Coprime (v 0) (v 1)

lemma primitive.ne_zero {v : Fin (d + 2) → ℕ} (hv : primitive v) : coeff v ≠ 0 := by
  intro h
  exact hv.1.ne' (by simpa [coeff] using congrFun h 0)

private lemma minor {v w : Fin (d + 2) → ℕ} (hv : primitive v) (hw : primitive w)
    (hne : v ≠ w) : ∃ i j, coeff v i * coeff w j - coeff v j * coeff w i ≠ 0 := by
  by_contra! h
  have hm (i) : v 0 * w i = v i * w 0 := by
    exact_mod_cast (show (v 0 : ℤ) * w i = (v i : ℤ) * w 0 from sub_eq_zero.mp (h 0 i))
  have h₁ : v 0 ∣ w 0 := hv.2.dvd_of_dvd_mul_left ⟨w 1, (hm 1).symm⟩
  have h₂ : w 0 ∣ v 0 := by
    apply hw.2.dvd_of_dvd_mul_left
    exact ⟨v 1, by rw [mul_comm, hm, mul_comm]⟩
  have he := Nat.dvd_antisymm h₁ h₂
  apply hne
  funext i
  apply Nat.eq_of_mul_eq_mul_left hv.1
  rw [hm, ← he, mul_comm]

private def form (v : Fin d → ℤ) : Torus d →+ Circle where
  toFun x := ∑ i, v i • x i
  map_zero' := by simp
  map_add' := by simp [smul_add, sum_add_distrib]

private def axis (i : Fin d) (y : Circle) : Torus d := fun j => if j = i then y else 0

private lemma form_axis (v : Fin d → ℤ) (i : Fin d) (y : Circle) :
    form v (axis i y) = v i • y := by
  change (∑ j, v j • axis i y j) = _
  simp [axis, smul_ite]

private lemma form_pair_onto {v w : Fin d → ℤ} {i j : Fin d}
    (hd : v i * w j - v j * w i ≠ 0) : Function.Surjective ((form v).prod (form w)) := by
  rintro ⟨y, z⟩
  let u := DivisibleBy.div y (v i * w j - v j * w i)
  let t := DivisibleBy.div z (v i * w j - v j * w i)
  refine ⟨axis i (w j • u - v j • t) + axis j (v i • t - w i • u), ?_⟩
  apply Prod.ext
  · simp only [AddMonoidHom.prod_apply, map_add, Prod.fst_add, form_axis, smul_sub, ← mul_smul]
    refine Eq.trans ?_ (DivisibleBy.div_cancel y hd)
    rw [sub_smul, mul_comm (v j) (v i)]
    unfold t u
    abel
  · simp only [AddMonoidHom.prod_apply, map_add, Prod.snd_add, form_axis, smul_sub, ← mul_smul]
    refine Eq.trans ?_ (DivisibleBy.div_cancel z hd)
    rw [sub_smul, mul_comm (w i) (v j), mul_comm (w j) (v i), mul_comm (w i) (w j)]
    unfold t u
    abel

def event (v : Fin d → ℕ) (r : ℝ) : Set (Torus d) := Strip.band (coeff v) 0 r

lemma event_measurable (v : Fin d → ℕ) (r : ℝ) : MeasurableSet (event v r) := by
  have hc : Continuous (fun z : Torus d => ∑ i, coeff v i • z i) := by fun_prop
  exact measurableSet_closedBall.preimage hc.measurable

lemma event_volume {v : Fin (d + 2) → ℕ} (hv : primitive v) {r : ℝ}
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1) : volume.real (event v r) = 2 * r := by
  rw [event, Strip.band, (Strip.measurePreserving_projection hv.ne_zero).measureReal_preimage
    measurableSet_closedBall.nullMeasurableSet, measureReal_def, AddCircle.volume_closedBall,
    min_eq_right hr', ENNReal.toReal_ofReal (by positivity)]

lemma event_inter {v w : Fin (d + 2) → ℕ} (hv : primitive v) (hw : primitive w)
    (hne : v ≠ w) (r s : ℝ) :
    volume.real (event v r ∩ event w s) = volume.real (event v r) * volume.real (event w s) := by
  obtain ⟨i, j, hd⟩ := minor hv hw hne
  have hc (a : Fin (d + 2) → ℤ) : Continuous (form a) := by
    change Continuous (fun z : Torus (d + 2) => ∑ i, a i • z i)
    fun_prop
  have hmp : MeasurePreserving ((form (coeff v)).prod (form (coeff w))) volume
      (volume.prod volume) :=
    AddMonoidHom.measurePreserving ((hc _).prodMk (hc _)) (form_pair_onto hd)
      (by rw [measure_univ, measure_univ])
  let A := Metric.closedBall (0 : Circle) r
  let B := Metric.closedBall (0 : Circle) s
  have hi : event v r ∩ event w s =
      ((form (coeff v)).prod (form (coeff w))) ⁻¹' (A ×ˢ B) := rfl
  rw [hi, hmp.measureReal_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    event, event, Strip.band, Strip.band,
    (Strip.measurePreserving_projection hv.ne_zero).measureReal_preimage
      measurableSet_closedBall.nullMeasurableSet,
    (Strip.measurePreserving_projection hw.ne_zero).measureReal_preimage
      measurableSet_closedBall.nullMeasurableSet, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul]
  rfl

end
end PPC.Dense
