import PCDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Finite multiplicative convolution on the signed differences. The middle sum
can be restricted to a finite Cartesian box containing the original support. -/

open Finset

namespace PPC
noncomputable section

variable {ι : Type*} {d : ℕ}

def diff (a : ℕ → Fin d → ℤ) (p : ℕ × ℕ) (i : Fin d) : ℚ :=
  ((a p.1 i - a p.2 i : ℤ) : ℚ)

theorem diff_ne {a : ℕ → Fin d → ℤ} (ha : CoordInj a) {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ pairs N) (i : Fin d) : diff a p i ≠ 0 := by
  exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr ((ha i).ne (mem_filter.mp hp).2))

def kernel (Y : ℕ) (x y : Fin d → ℚ) := ∏ i, cut Y (x i / y i)

def mass (a : ℕ → Fin d → ℤ) (N Y : ℕ) : ℝ :=
  ∑ p ∈ pairs N, ∑ q ∈ pairs N, kernel Y (diff a p) (diff a q)

theorem cut_nonneg' (Y : ℕ) (x : ℚ) : 0 ≤ cut Y x := by
  unfold cut
  split <;> positivity

theorem kernel_nonneg (Y : ℕ) (x y : Fin d → ℚ) : 0 ≤ kernel Y x y :=
  prod_nonneg fun _ _ => cut_nonneg' _ _

theorem mass_nonneg (a : ℕ → Fin d → ℤ) (N Y : ℕ) : 0 ≤ mass a N Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => kernel_nonneg _ _ _

theorem energy_nonneg {G : Type*} [Sub G] [DecidableEq G] (a : ℕ → G) (N : ℕ) :
    0 ≤ energy a N := by
  unfold energy
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split <;> norm_num

section
variable {β : Type*} [DecidableEq β] (s : Finset ι) (v : ι → β) (t : Finset β)
  (ht : ∀ i ∈ s, v i ∈ t)

include ht in
private theorem sum_at (f : β → ℝ) :
    ∑ z ∈ t, (∑ p ∈ s, if v p = z then (1 : ℝ) else 0) * f z = ∑ p ∈ s, f (v p) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp [ite_mul, ht p hp]

include ht in
theorem kernel_cs (k : β → β → ℝ) (hsymm : ∀ x y, k x y = k y x) :
    (∑ p ∈ s, ∑ q ∈ s, k (v p) (v q)) ^ 2 ≤
    (∑ p ∈ s, ∑ q ∈ s, if v p = v q then (1 : ℝ) else 0) *
    (∑ p ∈ s, ∑ q ∈ s, ∑ z ∈ t, k (v p) z * k z (v q)) := by
  let w := fun z => ∑ p ∈ s, if v p = z then (1 : ℝ) else 0
  let u := fun z => ∑ p ∈ s, k z (v p)
  have hw : ∑ z ∈ t, w z ^ 2 = ∑ p ∈ s, ∑ q ∈ s, if v p = v q then (1 : ℝ) else 0 := by
    simp_rw [sq]
    rw [sum_at s v t ht w]
    exact sum_comm
  have hu : ∑ z ∈ t, u z ^ 2 = ∑ p ∈ s, ∑ q ∈ s, ∑ z ∈ t, k (v p) z * k z (v q) := by
    have h (z : β) : u z ^ 2 = ∑ p ∈ s, ∑ q ∈ s, k (v p) z * k z (v q) := by
      simp_rw [← mul_sum, ← sum_mul, ← show ∀ p, k z (v p) = k (v p) z from fun p => hsymm _ _]
      exact sq _
    simp_rw [h]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have h := sum_mul_sq_le_sq_mul_sq t w u
  rw [hw, hu, sum_at s v t ht u] at h
  exact h
end

def BinaryBound (Y : ℕ) (B : ℝ) : Prop :=
  ∀ t : ℚ, t ≠ 0 → ∀ s : Finset ℚ,
    ∑ q ∈ s, cut Y q * cut Y (t / q) ≤ B * cut (Y^2) t

private theorem conv_coord {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    {Y : ℕ} {B : ℝ} (h : BinaryBound Y B) (T : Finset ℚ) :
    ∑ z ∈ T, cut Y (x / z) * cut Y (z / y) ≤ B * cut (Y^2) (x / y) := by
  have hinj : Function.Injective (fun z : ℚ => x / z) := by
    intro a b he
    simp only [div_eq_mul_inv] at he
    exact inv_injective (mul_left_cancel₀ hx he)
  have ht := h (x / y) (div_ne_zero hx hy) (T.image (fun z => x / z))
  rw [sum_image hinj.injOn] at ht
  refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) ht
  have he : x / y / (x / z) = z / y := by
    by_cases hz : z = 0
    · simp [hz]
    field_simp
  rw [he]

theorem kernel_convolution {Y : ℕ} {B : ℝ} (h : BinaryBound Y B)
    {x y : Fin d → ℚ} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (T : Fin d → Finset ℚ) :
    ∑ z ∈ Fintype.piFinset T, kernel Y x z * kernel Y z y ≤
      B ^ d * kernel (Y^2) x y := by
  unfold kernel
  simp_rw [← prod_mul_distrib]
  rw [← prod_univ_sum T (fun i z => cut Y (x i / z) * cut Y (z / y i))]
  have hprod := prod_le_prod₀ (s := univ)
    (fun i _ => sum_nonneg (s := T i) fun z _ =>
      mul_nonneg (cut_nonneg' Y (x i / z)) (cut_nonneg' Y (z / y i)))
    (fun i _ => conv_coord (hx i) (hy i) h (T i))
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using hprod

theorem collision_le_energy (a : ℕ → Fin d → ℤ) (N : ℕ) :
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, if diff a p = diff a q then (1 : ℝ) else 0) ≤
      energy a N := by
  have he (p q : ℕ × ℕ) : diff a p = diff a q ↔ a p.1 - a p.2 = a q.1 - a q.2 := by
    simp only [funext_iff, diff, Int.cast_inj, Pi.sub_apply]
  simp_rw [he]
  have hsub : pairs N ⊆ Icc 1 N ×ˢ Icc 1 N := filter_subset _ _
  refine le_trans (sum_le_sum (fun p _ => sum_le_sum_of_subset_of_nonneg hsub ?_))
    (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intros; split <;> norm_num
  · intros; refine sum_nonneg fun _ _ => ?_; split <;> norm_num

theorem mass_square {a : ℕ → Fin d → ℤ} (ha : CoordInj a) (N Y : ℕ)
    {B : ℝ} (h : BinaryBound Y B) (hsymm : ∀ x y, cut Y (x/y) = cut Y (y/x)) :
    mass a N Y ^ 2 ≤ energy a N * (B ^ d * mass a N (Y^2)) := by
  let T := fun i => (pairs N).image fun p => diff a p i
  have ht (p) (hp : p ∈ pairs N) : diff a p ∈ Fintype.piFinset T :=
    Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hp
  have hs (x y : Fin d → ℚ) : kernel Y x y = kernel Y y x :=
    prod_congr rfl fun i _ => hsymm (x i) (y i)
  refine (kernel_cs _ _ _ ht (kernel Y) hs).trans ?_
  refine mul_le_mul (collision_le_energy a N) ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _)) (energy_nonneg a N)
  unfold mass
  simp_rw [mul_sum]
  exact sum_le_sum fun p hp => sum_le_sum fun q hq =>
    kernel_convolution h (diff_ne ha hp) (diff_ne ha hq) T

end
end PPC
