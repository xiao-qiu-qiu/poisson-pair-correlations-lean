import PCWindow
import PCArc
import PCLiftDefs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! From periodized pair counts to centred representatives and products of open arcs. -/

open Filter Finset

namespace PPC
noncomputable section
open scoped Classical

variable {d : ℕ} {θ : Fin d → ℝ}

def centred (z : Circle) : ℝ := (AddCircle.equivIco (1 : ℝ) (-1/2) z).val

private lemma centred_mem (z : Circle) : -1 / 2 ≤ centred z ∧ centred z < 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-1/2) z).property
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

private lemma coe_centred (z : Circle) : (centred z : Circle) = z :=
  AddCircle.coe_equivIco

private lemma abs_centred (z : Circle) : |centred z| = ‖z‖ := by
  have h := centred_mem z
  have he : ‖(centred z : Circle)‖ = |centred z| := by
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
    rw [abs_one, abs_le]
    constructor <;> linarith
  rw [coe_centred] at he
  exact he.symm

private lemma shift_zero {z : Circle} {k : ℤ} {s R : ℝ}
    (hs : 0 < s) (hR : 2 * R < s) (h : |s * (centred z + k)| ≤ R) : k = 0 := by
  rw [abs_mul, abs_of_pos hs] at h
  have hlt : |centred z + k| < 1 / 2 :=
    (mul_lt_mul_iff_right₀ hs).mp (by linarith)
  obtain ⟨hl, hu⟩ := abs_lt.mp hlt
  have hc := centred_mem z
  have hk : (-1 : ℤ) < k ∧ k < 1 := by
    exact_mod_cast (show (-1 : ℝ) < k ∧ (k : ℝ) < 1 by constructor <;> linarith)
  omega

private lemma eventually_scales (hθ : Scaling θ) (R : Fin d → ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i, R i < (N : ℝ) ^ θ i := by
  refine eventually_all.mpr fun i => ?_
  exact ((tendsto_rpow_atTop (hθ.1 i)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (R i))

theorem pairCount_eventuallyEq_samples (x : ℕ → Torus d) (γ : Torus d)
    (hθ : Scaling θ) {B : Set (Fin d → ℝ)} (hB : Bornology.IsBounded B) :
    pairCount x γ θ B =ᶠ[atTop] samples (liftDiff x γ) θ B := by
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  filter_upwards [eventually_scales hθ (fun _ => 2 * R), eventually_gt_atTop 0] with N hs hN
  unfold pairCount samples
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  intro k hk
  apply ite_eq_right
  intro h
  apply hk
  funext i
  have hi := (norm_le_pi_norm _ i).trans (hR _ h)
  rw [Real.norm_eq_abs] at hi
  exact shift_zero (by positivity) (hs i) hi

theorem closeCount_le_pairCount (x : ℕ → Torus d) (hθ : Scaling θ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, closeCount x θ s N ≤ pairCount x 0 θ (cube d s) N := by
  have hB : Bornology.IsBounded (cube d s) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨s, fun y hy => ?_⟩
    refine (pi_norm_le_iff_of_nonneg hs.le).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact hy i
  filter_upwards [pairCount_eventuallyEq_samples x 0 hθ hB, eventually_gt_atTop 0]
    with N he hN
  rw [he]
  unfold closeCount samples
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun p _ => ?_
  split_ifs with hclose hmem hmem
  · exact le_rfl
  · exfalso
    apply hmem
    intro i
    change |(N : ℝ) ^ θ i * centred (x p.1 i - x p.2 i - 0)| ≤ s
    have hp : 0 < (N : ℝ) ^ θ i := by positivity
    rw [sub_zero, abs_mul, abs_of_pos hp, abs_centred, ← dist_eq_norm, mul_comm]
    exact ((lt_div_iff₀ hp).mp (hclose i)).le
  · exact zero_le_one
  · exact le_rfl

private lemma centred_arc (z : Circle) {m r : ℝ}
    (hl : -1 / 2 < m - r) (hu : m + r < 1 / 2) :
    |centred z - m| < r ↔ dist z (m : Circle) < r := by
  rw [dist_eq_norm]
  constructor
  · intro h
    have he : ‖((centred z - m : ℝ) : Circle)‖ = |centred z - m| := by
      apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      rw [abs_one]
      linarith
    rw [AddCircle.coe_sub, coe_centred] at he
    exact he.trans_lt h
  · intro h
    let w := centred (z - (m : Circle))
    have hw : |w| < r := (abs_centred _).trans_lt h
    have hmem : w + m ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hw
      constructor <;> linarith
    have hz : ((w + m : ℝ) : Circle) = z := by
      rw [AddCircle.coe_add, show (w : Circle) = _ from coe_centred (z - (m : Circle)),
        sub_add_cancel]
    have he : centred z = w + m := by
      rw [← hz]
      exact AddCircle.equivIco_coe_of_mem hmem
    rwa [he, add_sub_cancel_right]

lemma scaled_interval_arc (z : Circle) {l u s : ℝ} (hlu : l < u)
    (hl : -2 * l < s) (hu : 2 * u < s) :
    (l < s * centred z ∧ s * centred z < u) ↔
      dist z (((l + u) / (2 * s) : ℝ) : Circle) < (u - l) / (2 * s) := by
  have hs : 0 < s := by linarith
  let m := (l + u) / (2 * s)
  let r := (u - l) / (2 * s)
  have hml : m - r = l / s := by
    unfold m r
    ring
  have hmu : m + r = u / s := by
    unfold m r
    ring
  have hl' : -1 / 2 < m - r := by rw [hml, lt_div_iff₀ hs]; linarith
  have hu' : m + r < 1 / 2 := by rw [hmu, div_lt_iff₀ hs]; linarith
  rw [← centred_arc z hl' hu', abs_lt, mul_comm s, ← div_lt_iff₀ hs, ← lt_div_iff₀ hs,
    ← hml, ← hmu]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma affine_dist (a a' : ℤ) (b b' γ α m : Circle) :
    dist (a • α + b - (a' • α + b') - γ) m =
      dist ((a - a') • α) (m + γ - b + b') := by
  rw [dist_eq_norm, dist_eq_norm, sub_smul]
  congr 1
  abel

/-- One choice of centres works simultaneously for all parameters `α`. -/
theorem samples_qbox_eq_arcs (a : ℕ → Fin d → ℤ) (b : ℕ → Torus d) (γ : Torus d)
    (hθ : Scaling θ) {l u : Fin d → ℚ} (hlu : ∀ i, l i < u i) :
    ∀ᶠ N : ℕ in atTop, ∃ c : ℕ × ℕ → Torus d, ∀ α : Torus d,
      samples (liftDiff (points a b α) γ) θ (qbox l u) N =
        (1 / (N : ℝ)) * ∑ p ∈ pairs N,
          (Set.univ.pi fun i => arc (a p.1 i - a p.2 i) (c p i)
            (rad l u θ N i)).indicator (fun _ => (1 : ℝ)) α := by
  filter_upwards [eventually_scales hθ (fun i => max (-2 * (l i : ℝ)) (2 * (u i : ℝ)))]
    with N hN
  let m (i : Fin d) : Circle := ((((l i : ℝ) + u i) / (2 * (N : ℝ) ^ θ i) : ℝ) : Circle)
  let c (p : ℕ × ℕ) (i : Fin d) := m i + γ i - b p.1 i + b p.2 i
  refine ⟨c, fun α => ?_⟩
  unfold samples
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have he : (fun i => (N : ℝ) ^ θ i * liftDiff (points a b α) γ p i) ∈ qbox l u ↔
      α ∈ Set.univ.pi (fun i => arc (a p.1 i - a p.2 i) (c p i) (rad l u θ N i)) := by
    simp only [qbox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    refine forall_congr' fun i => ?_
    obtain ⟨hl, hu⟩ := max_lt_iff.mp (hN i)
    have h := scaled_interval_arc (points a b α p.1 i - points a b α p.2 i - γ i)
      (by exact_mod_cast hlu i : (l i : ℝ) < u i) hl hu
    unfold points at h
    rw [affine_dist] at h
    exact h
  simp only [Set.indicator, he]

end
end PPC
