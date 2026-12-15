import PCDefs
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! Haar volume of strips and small anisotropic boxes on the torus. -/

open MeasureTheory Finset

namespace PPC.Strip
noncomputable section

variable {d N : ℕ} {θ : Fin d → ℝ} {s δ : ℝ} {h : Fin d → ℤ}

private def projection (h : Fin d → ℤ) : Torus d →+ Circle where
  toFun z := ∑ i, h i • z i
  map_zero' := by simp
  map_add' := by simp [smul_add, sum_add_distrib]

/-- A single nonzero coordinate suffices, by divisibility of the circle. -/
theorem measurePreserving_projection (hh : h ≠ 0) :
    MeasurePreserving (fun z : Torus d => ∑ i, h i • z i) volume volume := by
  apply AddMonoidHom.measurePreserving (f := projection h)
  · change Continuous (fun z : Torus d => ∑ i, h i • z i)
    fun_prop
  · obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra! hz
      exact hh (funext hz)
    intro y
    refine ⟨fun j => if j = i then DivisibleBy.div y (h i) else 0, ?_⟩
    change (∑ j, h j • (if j = i then DivisibleBy.div y (h i) else 0)) = y
    rw [sum_eq_single i]
    · simpa using DivisibleBy.div_cancel y hi
    · intro j _ hji
      simp [hji]
    · simp
  · rw [measure_univ, measure_univ]

def band (h : Fin d → ℤ) (c : Circle) (r : ℝ) : Set (Torus d) :=
  (fun z => ∑ i, h i • z i) ⁻¹' Metric.closedBall c r

theorem volume_band (hh : h ≠ 0) (c : Circle) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (band h c r) ≤ 2 * r := by
  rw [band, (measurePreserving_projection hh).measureReal_preimage
    measurableSet_closedBall.nullMeasurableSet, measureReal_def, AddCircle.volume_closedBall,
    ENNReal.toReal_ofReal (le_min zero_le_one (by positivity : 0 ≤ 2 * r))]
  exact min_le_right _ _

/-- Capping the numerator by one keeps the volume formula valid even at `N = 1`. -/
def box (θ : Fin d → ℝ) (s : ℝ) (N : ℕ) (x : Torus d) : Set (Torus d) :=
  Set.univ.pi fun i => Metric.ball (x i) (min s 1 / (N : ℝ) ^ θ i / 2)

theorem measurableSet_box (θ : Fin d → ℝ) (s : ℝ) (N : ℕ) (x : Torus d) :
    MeasurableSet (box θ s N x) :=
  (measurableSet_pi (Set.to_countable _)).mpr (.inl fun _ _ => measurableSet_ball)

theorem volume_box (hθ : Scaling θ) (hs : 0 < s) (hN : 0 < N) (x : Torus d) :
    volume.real (box θ s N x) = (min s 1) ^ d / (N : ℝ) := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hvol (i : Fin d) :
      (volume (Metric.ball (x i) (min s 1 / (N : ℝ) ^ θ i / 2))).toReal =
        min s 1 / (N : ℝ) ^ θ i := by
    have hY := Real.one_le_rpow hN' (hθ.1 i).le
    have hw := (div_le_one (zero_lt_one.trans_le hY)).mpr ((min_le_right s 1).trans hY)
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), min_eq_right hw,
      ENNReal.toReal_ofReal (by positivity)]
  rw [box, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp_rw [hvol]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos (by positivity), hθ.2, Real.rpow_one]

private theorem dist_lt_half {x z : Torus d} (hz : z ∈ box θ s N x) (i : Fin d) :
    dist (z i) (x i) < s / (N : ℝ) ^ θ i / 2 := by
  have hm := Metric.mem_ball.mp (Set.mem_pi.mp hz i (Set.mem_univ _))
  exact hm.trans_le (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left s 1) (by positivity)) (by norm_num))

theorem close_of_inter {x y : Torus d} (hne : (box θ s N x ∩ box θ s N y).Nonempty) :
    ∀ i, dist (x i) (y i) < s / (N : ℝ) ^ θ i := by
  obtain ⟨z, hx, hy⟩ := hne
  intro i
  apply (dist_triangle (x i) (z i) (y i)).trans_lt
  rw [dist_comm (x i)]
  exact (add_lt_add (dist_lt_half hx i) (dist_lt_half hy i)).trans_eq (add_halves _)

theorem box_subset_band (hs : 0 < s) (hδ : 0 < δ) (hN : 0 < N)
    (hh : ∀ i, |(h i : ℝ)| ≤ δ * (N : ℝ) ^ θ i) {x : Torus d} {c : Circle}
    (hx : ‖(∑ i, h i • x i) - c‖ ≤ δ) :
    box θ s N x ⊆ band h c (δ * (1 + d * s)) := by
  intro z hz
  have hterm (i : Fin d) : ‖h i • (z i - x i)‖ ≤ δ * s := by
    have hdist : dist (z i) (x i) ≤ s / (N : ℝ) ^ θ i :=
      (dist_lt_half hz i).le.trans (half_le_self (by positivity))
    calc
      _ ≤ ‖h i‖ * ‖z i - x i‖ := norm_zsmul_le _ _
      _ = |(h i : ℝ)| * dist (z i) (x i) := by
        rw [← Int.norm_cast_real, Real.norm_eq_abs, dist_eq_norm]
      _ ≤ δ * (N : ℝ) ^ θ i * (s / (N : ℝ) ^ θ i) :=
        mul_le_mul (hh i) hdist dist_nonneg (by positivity)
      _ = δ * s := by
        rw [mul_assoc, mul_div_cancel₀ _ (by positivity : (N : ℝ) ^ θ i ≠ 0)]
  apply Metric.mem_closedBall.mpr
  apply (dist_triangle _ (∑ i, h i • x i) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hterm i)) hx).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end PPC.Strip
