import PCDefs
import Mathlib.Tactic.Linarith

/-! A second moment bound for equal-volume sets in a common region. -/

open MeasureTheory Finset

namespace PPC.Strip

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem integral_sq_bound {f : Ω → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun z => f z ^ 2) μ) {B : ℝ} (hB : 0 < B)
    (hμ : μ.real Set.univ ≤ B) :
    (∫ z, f z ∂μ) ^ 2 ≤ B * ∫ z, f z ^ 2 ∂μ := by
  let M := ∫ z, f z ∂μ
  have h := integral_mono (hf.const_mul (2 * B * M))
    ((hf₂.const_mul (B ^ 2)).add (integrable_const (M ^ 2))) fun z => by
      change 2 * B * M * f z ≤ B ^ 2 * f z ^ 2 + M ^ 2
      nlinarith only [sq_nonneg (B * f z - M)]
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hf₂.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at h
  change 2 * B * M * M ≤ B ^ 2 * (∫ z, f z ^ 2 ∂μ) + μ.real Set.univ * M ^ 2 at h
  apply (mul_le_mul_iff_right₀ hB).mp
  change B * M ^ 2 ≤ B * (B * ∫ z, f z ^ 2 ∂μ)
  nlinarith only [h, mul_le_mul_of_nonneg_right hμ (sq_nonneg M)]

/-- Integrate the square of the number of sets containing a point. -/
private theorem second_moment (I : Finset ℕ) (A : ℕ → Set Ω)
    (hm : ∀ n, MeasurableSet (A n)) {B : ℝ} (hB : 0 < B) (hμ : μ.real Set.univ ≤ B) :
    (∑ n ∈ I, μ.real (A n)) ^ 2 ≤
      B * ∑ p ∈ I ×ˢ I, μ.real (A p.1 ∩ A p.2) := by
  let F (z : Ω) := ∑ n ∈ I, (A n).indicator (1 : Ω → ℝ) z
  let G (p : ℕ × ℕ) := (A p.1 ∩ A p.2).indicator (1 : Ω → ℝ)
  have hi (n : ℕ) (_ : n ∈ I) : Integrable ((A n).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm n)
  have hj (p) (_ : p ∈ I ×ˢ I) : Integrable (G p) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm p.1).inter (hm p.2))
  have hsquare : (fun z => F z ^ 2) = fun z => ∑ p ∈ I ×ˢ I, G p z := by
    funext z
    unfold F
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    by_cases hn : z ∈ A n <;> by_cases hm' : z ∈ A m <;>
      simp [G, Set.indicator, hn, hm']
  have hiF : Integrable F μ := integrable_finsetSum I hi
  have hiF₂ : Integrable (fun z => F z ^ 2) μ := by
    rw [hsquare]
    exact integrable_finsetSum _ hj
  have h := integral_sq_bound hiF hiF₂ hB hμ
  rw [hsquare, integral_finsetSum _ hj] at h
  unfold F G at h
  rw [integral_finsetSum _ hi] at h
  simpa only [integral_indicator_one (hm _),
    integral_indicator_one ((hm _).inter (hm _))] using h

/-- If `A n` for `n ∈ I` lie in `S`, each has mass `v` and intersections force
`R`, then `R` holds for many ordered pairs, including the diagonal. -/
theorem occupancy (I : Finset ℕ) (A : ℕ → Set Ω) {S : Set Ω} {B v : ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hvol : ∀ n, μ.real (A n) = v)
    (hsub : ∀ n ∈ I, A n ⊆ S) (hB : 0 < B) (hS : μ.real S ≤ B) (hv : 0 < v)
    (R : ℕ × ℕ → Prop) [DecidablePred R]
    (hR : ∀ m n, (A m ∩ A n).Nonempty → R (m, n)) :
    (I.card : ℝ) ^ 2 * v ≤ B * ∑ p ∈ I ×ˢ I, if R p then (1 : ℝ) else 0 := by
  have h := second_moment (μ := μ.restrict S) I A hm hB
    ((measureReal_restrict_apply_univ S).trans_le hS)
  have hmass : ∑ n ∈ I, (μ.restrict S).real (A n) = (I.card : ℝ) * v := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun n hn => ?_
    rw [measureReal_restrict_apply (hm n), Set.inter_eq_self_of_subset_left (hsub n hn), hvol]
  rw [hmass] at h
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [mul_assoc, ← sq, ← mul_pow, mul_assoc B, sum_mul]
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) hB.le)
  rw [measureReal_restrict_apply ((hm _).inter (hm _))]
  split_ifs with hr
  · rw [one_mul, ← hvol p.1]
    exact measureReal_mono (Set.inter_subset_left.trans Set.inter_subset_left)
  · have he : A p.1 ∩ A p.2 = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne => hr (hR _ _ hne)
    simp [he]

end PPC.Strip
