import PCDefs
import Mathlib.Tactic.Linarith

/-! A finite event family. No independence assumption is imposed. -/

open MeasureTheory Finset Filter

namespace PPC
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def hits (s : Finset ι) (A : ι → Set Ω) (x : Ω) : ℝ :=
  ∑ p ∈ s, (A p).indicator (fun _ => (1:ℝ)) x

def cov (μ : Measure Ω) (A B : Set Ω) : ℝ :=
  μ.real (A ∩ B) - μ.real A * μ.real B

theorem finite_chebyshev (s : Finset ι) (A : ι → Set Ω)
    (hm : ∀ p ∈ s, MeasurableSet (A p)) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 * μ.real {x | ε ≤ |hits s A x - ∑ p ∈ s, μ.real (A p)|} ≤
      ∑ p ∈ s, ∑ q ∈ s, cov μ (A p) (A q) := by
  let F := hits s A
  let M := ∑ p ∈ s, μ.real (A p)
  let G (p q : ι) := (A p ∩ A q).indicator (1 : Ω → ℝ)
  have hi (p : ι) (hp : p ∈ s) : Integrable ((A p).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm p hp)
  have hj (p) (hp : p ∈ s) (q) (hq : q ∈ s) : Integrable (G p q) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm p hp).inter (hm q hq))
  have he : (fun x => F x ^ 2) = fun x => ∑ p ∈ s, ∑ q ∈ s, G p q x := by
    funext x
    unfold F hits
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hp : x ∈ A p <;> by_cases hq : x ∈ A q <;>
      simp [G, Set.indicator, hp, hq]
  have hf : Integrable F μ := integrable_finsetSum s hi
  have hf2 : Integrable (fun x => F x ^ 2) μ := by
    rw [he]
    exact integrable_finsetSum s fun p hp => integrable_finsetSum s (hj p hp)
  have im : ∫ x, F x ∂μ = M := by
    change (∫ x, ∑ p ∈ s, (A p).indicator (1 : Ω → ℝ) x ∂μ) = _
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun p hp => integral_indicator_one (hm p hp)
  have isq : (∫ x, F x ^ 2 ∂μ) = ∑ p ∈ s, ∑ q ∈ s, μ.real (A p ∩ A q) := by
    rw [he, integral_finsetSum _ (fun p hp => integrable_finsetSum _ (hj p hp))]
    refine sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum _ (hj p hp)]
    exact sum_congr rfl fun q hq => integral_indicator_one ((hm p hp).inter (hm q hq))
  have hc : Integrable (fun x => (F x - M)^2) μ := by
    simp_rw [sub_sq]
    exact (hf2.sub ((hf.const_mul 2).mul_const M)).add (integrable_const _)
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => sq_nonneg (F x - M))) hc (ε^2)
  have hs : {x | ε ≤ |F x - M|} ⊆ {x | ε ^ 2 ≤ (F x - M)^2} := by
    intro x hx
    change ε ^ 2 ≤ (F x - M)^2
    simpa only [sq_abs] using pow_le_pow_left₀ hε (show ε ≤ |F x - M| from hx) 2
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (sq_nonneg ε)).trans (hu.trans_eq ?_)
  simp_rw [sub_sq]
  have hlin : Integrable (fun x => 2 * F x * M) μ := (hf.const_mul 2).mul_const M
  have hdiff : Integrable (fun x => F x ^ 2 - 2 * F x * M) μ := hf2.sub hlin
  rw [integral_add hdiff (integrable_const _),
    integral_sub hf2 hlin, integral_mul_const, integral_const_mul,
    im, isq, integral_const, probReal_univ, one_smul]
  simp only [cov, sum_sub_distrib, ← mul_sum, ← sum_mul]
  unfold M
  ring

end
end PPC
