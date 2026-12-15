import PCFejerDefs
import PCSteinDefs
import PCMixed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! Orthogonality for the scalar argument, with arbitrary fixed phases. -/

open MeasureTheory Finset
open scoped ComplexConjugate

namespace PPC.Scalar
noncomputable section

abbrev Pair := ℕ × ℕ
abbrev Param := Torus 1

def wave (u : ℤ) (x : Param) : ℂ := fourier u (x 0)

theorem wave_norm (u : ℤ) (x : Param) : ‖wave u x‖ = 1 := by
  rw [wave, fourier_apply]
  exact _root_.Circle.norm_coe _

theorem wave_cont (u : ℤ) : Continuous (wave u) :=
  (fourier u).continuous.comp (continuous_apply 0)

theorem wave_orth (u : ℤ) (hu : u ≠ 0) : ∫ x, wave u x = 0 := by
  let y : Param := fun _ => ((1:ℝ) / 2 / u : ℝ)
  have he (x : Param) : wave u (x + y) = -wave u x :=
    fourier_add_half_inv_index hu one_pos (x 0)
  have h := integral_add_right_eq_self (μ := (volume : Measure Param)) (wave u) y
  simp_rw [he] at h
  rw [integral_neg] at h
  exact neg_eq_self.mp h

theorem wave_pair (u v : ℤ) (b c : ℂ) :
    (∫ x, (b * wave u x) * conj (c * wave v x)) =
      if u = v then b * conj c else 0 := by
  have he (x : Param) : (b * wave u x) * conj (c * wave v x) =
      b * conj c * wave (u - v) x := by
    rw [map_mul, sub_eq_add_neg]
    unfold wave
    rw [fourier_add, fourier_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  by_cases h : u = v
  · subst v
    simp [wave]
  rw [ite_eq_right h, wave_orth _ (sub_ne_zero.mpr h), mul_zero]

theorem energy_identity {ι : Type*} (s : Finset ι) (u : ι → ℤ) (b : ι → ℂ) :
    ((∫ x : Param, ‖∑ i ∈ s, b i * wave (u i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if u i = u j then b i * conj (b j) else 0 := by
  let f (i : ι) (x : Param) := b i * wave (u i) x
  have hf (i j : ι) : Integrable (fun x => f i x * conj (f j x)) := by
    have hc (k) : Continuous (f k) := continuous_const.mul (wave_cont _)
    exact ((hc i).mul (continuous_star.comp (hc j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_complex_ofReal]
  have he (x : Param) :
      ((‖∑ i ∈ s, b i * wave (u i) x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, f i x * conj (f j x) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sum, sum_mul_sum, f]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  exact sum_congr rfl fun j _ => wave_pair _ _ _ _

theorem energy_le {ι : Type*} (s : Finset ι) (u : ι → ℤ) (b : ι → ℂ)
    {B : ℝ} (hb : ∀ i ∈ s, ‖b i‖ ≤ B) :
    (∫ x : Param, ‖∑ i ∈ s, b i * wave (u i) x‖ ^ 2) ≤
      B^2 * ∑ i ∈ s, ∑ j ∈ s, if u i = u j then (1:ℝ) else 0 := by
  have hn := integral_nonneg (μ := (volume : Measure Param))
    (fun x => sq_nonneg ‖∑ i ∈ s, b i * wave (u i) x‖)
  have h := congrArg norm (energy_identity s u b)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h
  rw [h]
  simp_rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
  split
  · rw [norm_mul, Complex.norm_conj, mul_one, sq]
    exact mul_le_mul (hb i hi) (hb j hj) (norm_nonneg _) ((norm_nonneg _).trans (hb i hi))
  · simp

variable (a : ℕ → ℤ) (b : ℕ → Circle)

def val (x : Param) (n : ℕ) : Circle := a n • x 0 + b n

def freq (h : ℤ) (p : Pair) := h * (a p.1 - a p.2)

def gap (p : Pair) := (a p.1 - a p.2).natAbs

def off (N : ℕ) (h : ℤ) (x : Param) :=
  ∑ p ∈ pairs N, fourier h (val a b x p.1 - val a b x p.2)

theorem fourier_plus (h : ℤ) (x y : Circle) :
    fourier h (x+y) = fourier h x * fourier h y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, _root_.Circle.coe_mul]

theorem fourier_minus (h : ℤ) (x y : Circle) :
    fourier h (x-y) = fourier h x * conj (fourier h y) := by
  rw [sub_eq_add_neg, fourier_plus, ← fourier_neg]
  simp only [fourier_apply, smul_neg, neg_smul]

theorem wave_val (x : Param) (n : ℕ) (h : ℤ) :
    fourier h (val a b x n) = fourier h (b n) * wave (h * a n) x := by
  rw [val, add_comm, fourier_plus, wave, fourier_apply (n := h * a n), mul_smul]
  rfl

theorem wave_diff (x : Param) (p : Pair) (h : ℤ) :
    fourier h (val a b x p.1 - val a b x p.2) =
      fourier h (b p.1 - b p.2) * wave (freq a h p) x := by
  rw [val, val, add_sub_add_comm, ← sub_smul, add_comm, fourier_plus, wave, freq,
    fourier_apply (n := h * _), mul_smul]
  rfl

theorem off_cont (N : ℕ) (h : ℤ) : Continuous (off a b N h) := by
  unfold off val
  fun_prop

theorem off_eq (N : ℕ) (h : ℤ) (x : Param) :
    off a b N h x =
      ((‖∑ n ∈ Icc 1 N, fourier h (val a b x n)‖ ^ 2 : ℝ) : ℂ) - (N:ℂ) := by
  let f (n : ℕ) := fourier h (val a b x n)
  let s := Icc 1 N
  have hd : (s ×ˢ s).filter (fun p => ¬ p.1 ≠ p.2) = s.diag := by
    rw [diag_eq_filter]
    simp
  have hf (i : ℕ) : f i * conj (f i) = 1 := by
    unfold f
    rw [← fourier_minus, sub_self, fourier_eval_zero]
  have hs : ∑ p ∈ s.diag, f p.1 * conj (f p.2) = (N:ℂ) := by
    rw [sum_diag]
    simp [hf, s, Nat.card_Icc]
  rw [eq_sub_iff_add_eq, Complex.sq_norm, ← Complex.mul_conj,
    map_sum, sum_mul_sum]
  unfold off pairs
  simp_rw [fourier_minus]
  rw [← hs, ← hd, sum_filter_add_sum_filter_not, sum_product]

theorem off_integral_le (ha : Function.Injective a) (N : ℕ) {h : ℤ} (hh : h ≠ 0) :
    ∫ x, ‖off a b N h x‖ ≤ 2 * N := by
  let s := Icc 1 N
  let U := fun x => ∑ n ∈ s, fourier h (val a b x n)
  have hu : Continuous U := by unfold U val; fun_prop
  have hint : Integrable (fun x => ‖U x‖ ^ 2) :=
    (hu.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, ‖U x‖ ^ 2) ≤ N := by
    have h0 := energy_le s (fun n => h * a n) (fun n => fourier h (b n)) (B := 1)
      (fun _ _ => le_of_eq (_root_.Circle.norm_coe _))
    have hsum (n) (hn : n ∈ s) :
        (∑ m ∈ s, if h * a n = h * a m then (1:ℝ) else 0) = 1 := by
      simp [mul_right_inj' hh, ha.eq_iff, hn]
    rw [sum_congr rfl hsum] at h0
    unfold U
    simp_rw [wave_val]
    simpa [s, Nat.card_Icc] using h0
  have ho : Integrable (fun x => ‖off a b N h x‖) :=
    (off_cont a b N h).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono ho (hint.add (integrable_const (N:ℝ))) ?_).trans ?_
  · intro x
    change ‖off a b N h x‖ ≤ ‖U x‖ ^ 2 + (N:ℝ)
    rw [off_eq]
    apply (norm_sub_le _ _).trans
    change _ ≤ ‖U x‖ ^ 2 + (N:ℝ)
    simp [Complex.norm_real, U, s]
  · simp only [Pi.add_apply]
    rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith

def block (N : ℕ) (F : Finset ℕ) (c : ℕ → ℂ) (x : Param) :=
  ∑ h ∈ F, c h * off a b N h x

theorem block_cont (N : ℕ) (F : Finset ℕ) (c : ℕ → ℂ) : Continuous (block a b N F c) :=
  continuous_finsetSum _ fun h _ => continuous_const.mul (off_cont a b N h)

theorem block_l1 (ha : Function.Injective a) (N : ℕ) (F : Finset ℕ) (c : ℕ → ℂ)
    (hF : ∀ h ∈ F, 0 < h) {B : ℝ} (hc : ∀ h ∈ F, ‖c h‖ ≤ B) :
    ∫ x, ‖block a b N F c x‖ ≤ (F.card:ℝ) * (B * (2 * N)) := by
  have hi (h : ℕ) : Integrable (fun x => ‖off a b N h x‖) :=
    (off_cont a b N h).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (h : ℕ) (_ : h ∈ F) : Integrable (fun x => ‖c h‖ * ‖off a b N h x‖) :=
    (hi h).const_mul _
  have hb : Integrable (fun x => ‖block a b N F c x‖) :=
    (block_cont _ _ _ _ _).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hb (integrable_finsetSum F hj) ?_).trans ?_
  · intro x
    change ‖block a b N F c x‖ ≤ ∑ h ∈ F, ‖c h‖ * ‖off a b N h x‖
    simpa only [block, norm_mul] using norm_sum_le F (fun h => c h * off a b N h x)
  rw [integral_finsetSum F hj, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun h hh => ?_
  rw [integral_const_mul]
  exact mul_le_mul (hc h hh) (off_integral_le a b ha N
    (by exact_mod_cast (hF h hh).ne' : (h:ℤ) ≠ 0)) (integral_nonneg fun _ => norm_nonneg _)
    ((norm_nonneg _).trans (hc h hh))

theorem block_l2 (N : ℕ) (F : Finset ℕ) (c : ℕ → ℂ) {B : ℝ}
    (hc : ∀ h ∈ F, ‖c h‖ ≤ B) :
    ∫ x, ‖block a b N F c x‖ ^ 2 ≤ B^2 * Stein.M (pairs N) (gap a) F := by
  let s := pairs N ×ˢ F
  let u := fun t : Pair × ℕ => freq a t.2 t.1
  let v := fun t : Pair × ℕ => c t.2 * fourier t.2 (b t.1.1 - b t.1.2)
  have hv (i) (hi : i ∈ s) : ‖v i‖ ≤ B := by
    unfold v
    rw [norm_mul, fourier_apply, _root_.Circle.norm_coe, mul_one]
    exact hc _ (mem_product.mp hi).2
  have he (x : Param) : block a b N F c x = ∑ i ∈ s, v i * wave (u i) x := by
    rw [sum_product, sum_comm]
    unfold block off
    simp_rw [mul_sum, wave_diff, v, u, mul_assoc]
  simp_rw [he]
  refine (energy_le s u v hv).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B))
  simp only [s, sum_product, Stein.M]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun q _ => sum_le_sum fun h _ => sum_le_sum fun k _ => ?_
  split
  next hEq =>
    have h' := congrArg Int.natAbs hEq
    simp only [u, freq, Int.natAbs_mul, Int.natAbs_natCast] at h'
    rw [ite_eq_left (by unfold gap; simpa only [mul_comm] using h')]
  split <;> norm_num

end
end PPC.Scalar
