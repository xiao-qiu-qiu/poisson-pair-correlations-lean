import PCWave
import PCTenthDefs
import PCVariance

/-! Split frequencies before taking absolute values in the scalar second moment. -/

open MeasureTheory Finset Filter
open scoped ComplexConjugate

namespace PPC.Scalar
noncomputable section

def bad (c : ℝ) (X : ℕ) := Icc 1 X \ good c X

def merge (b : ℤ → ℂ) (h : ℕ) := b h + conj (b (-(h : ℤ)))

private theorem signed_sum (X : ℕ) (f : ℤ → ℂ) :
    ∑ h ∈ Icc (-(X:ℤ)) X, f h =
      f 0 + ∑ h ∈ Icc 1 X, (f h + f (-(h:ℤ))) := by
  have he : Icc (-(X:ℤ)) X = insert 0
      (((Icc 1 X).image fun h : ℕ => (h:ℤ)) ∪ ((Icc 1 X).image fun h : ℕ => -(h:ℤ))) := by
    ext h
    simp only [mem_Icc, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases lt_trichotomy h 0 with hh | hh | hh
      · exact Or.inr (Or.inr ⟨(-h).toNat, by omega, by omega⟩)
      · exact Or.inl hh
      · exact Or.inr (Or.inl ⟨h.toNat, by omega, by omega⟩)
    rintro (rfl | ⟨n,⟨_,_⟩,rfl⟩ | ⟨n,⟨_,_⟩,rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 X).image fun h : ℕ => (h:ℤ))
      ((Icc 1 X).image fun h : ℕ => -(h:ℤ)) := by
    rw [disjoint_left]
    simp only [mem_image, mem_Icc]
    rintro _ ⟨m,⟨_,_⟩,rfl⟩ ⟨n,⟨_,_⟩,h⟩
    omega
  rw [he, sum_insert (by simp), sum_union hd, sum_image (by
    exact (Int.ofNat_injective).injOn), sum_image (by
    intro a _ b _ h; simpa using h), sum_add_distrib]

def polyCount (a : ℕ → ℤ) (b : ℕ → Circle) (N D : ℕ) (f : ℤ → ℂ) (x : Param) :=
  (1/(N:ℝ)) * ∑ p ∈ pairs N, trigEval D f (val a b x p.1 - val a b x p.2)

theorem polyCount_eq (a : ℕ → ℤ) (b : ℕ → Circle) {N : ℕ} (hN : 1 ≤ N)
    (X : ℕ) (f : ℤ → ℂ) (c : ℝ) (x : Param) :
    polyCount a b N X f x = ((N:ℝ) - 1) * (f 0).re +
      (1/(N:ℝ)) * (block a b N (good c X) (merge f) x +
        block a b N (bad c X) (merge f) x).re := by
  have hf (y : Circle) : trigEval X f y = (f 0).re +
      (∑ h ∈ Icc 1 X, merge f h * fourier h y).re := by
    rw [trigEval, signed_sum, fourier_zero, mul_one, Complex.add_re,
      Complex.re_sum, Complex.re_sum]
    congr 1
    refine sum_congr rfl fun h _ => ?_
    rw [fourier_neg, merge, add_mul, Complex.add_re, Complex.add_re]
    simp [Complex.mul_re]
  have hgood : good c X ⊆ Icc 1 X := filter_subset _ _
  unfold polyCount block bad off
  rw [add_comm (∑ _ ∈ good c X, _), sum_sdiff hgood]
  simp_rw [hf]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, pairs_card, Nat.cast_mul,
      Nat.cast_sub hN, Nat.cast_one]
  congr 1
  · have hn : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
  simp_rw [← Complex.re_sum, mul_sum]
  rw [sum_comm]

theorem merge_bound {X : ℕ} {f : ℤ → ℂ} {B : ℝ}
    (hf : ∀ h ∈ Icc (-(X:ℤ)) X, ‖f h‖ ≤ B) (h : ℕ) (hh : h ∈ Icc 1 X) :
    ‖merge f h‖ ≤ 2 * B := by
  obtain ⟨_,_⟩ := mem_Icc.mp hh
  unfold merge
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj, two_mul]
  exact add_le_add (hf _ (mem_Icc.mpr (by omega))) (hf _ (mem_Icc.mpr (by omega)))

theorem polyCount_prob (a : ℕ → ℤ) (b : ℕ → Circle) (ha : Function.Injective a)
    {N : ℕ} (hN : 1 ≤ N) (X : ℕ) (c : ℝ) {f : ℤ → ℂ} {B ε : ℝ}
    (hf : ∀ h ∈ Icc (-(X:ℤ)) X, ‖f h‖ ≤ B / N) (hε : 0 < ε) :
    volume.real {x | ε ≤ |polyCount a b N X f x - ((N:ℝ)-1)*(f 0).re|} ≤
      ((2*(B/N))^2 * Stein.M (pairs N) (gap a) (good c X)) / ((N:ℝ)*(ε/2))^2 +
      ((bad c X).card * (2*(B/N) * (2*N))) / ((N:ℝ)*(ε/2)) := by
  let G := block a b N (good c X) (merge f)
  let H := block a b N (bad c X) (merge f)
  let T := (N:ℝ)*(ε/2)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : 0 < T := by unfold T; positivity
  have hi : Integrable (fun x => ‖G x‖^2) :=
    ((block_cont _ _ _ _ _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => ‖H x‖) :=
    (block_cont _ _ _ _ _).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : {x | ε ≤ |polyCount a b N X f x - ((N:ℝ)-1)*(f 0).re|} ⊆
      {x | T^2 ≤ ‖G x‖^2} ∪ {x | T ≤ ‖H x‖} := by
    intro x hx
    change ε ≤ |polyCount _ _ _ _ _ _ - _| at hx
    rw [polyCount_eq a b hN X f c, add_sub_cancel_left, abs_mul,
      abs_of_pos (by positivity : 0 < 1/(N:ℝ))] at hx
    have hl : ε ≤ 1/(N:ℝ) * (‖G x‖ + ‖H x‖) :=
      hx.trans (mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (norm_add_le _ _)) (by positivity))
    field_simp at hl
    change T^2 ≤ ‖G x‖^2 ∨ T ≤ ‖H x‖
    by_cases h : T ≤ ‖H x‖
    · exact Or.inr h
    left
    exact pow_le_pow_left₀ ht.le (by unfold T at *; nlinarith) 2
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ ?_))
  · apply (le_div_iff₀' (sq_pos_of_pos ht)).mpr
    exact (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun x => sq_nonneg ‖G x‖)) hi (T^2)).trans
      (block_l2 _ _ _ _ _ (fun h hh => merge_bound hf h (mem_filter.mp hh).1))
  · apply (le_div_iff₀' ht).mpr
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      (fun x => norm_nonneg (H x))) hj T).trans (block_l1 _ _ ha _ _ _
        (fun _ hh => (mem_Icc.mp (mem_sdiff.mp hh).1).1)
        (fun h hh => merge_bound hf h (mem_sdiff.mp hh).1))

end
end PPC.Scalar
