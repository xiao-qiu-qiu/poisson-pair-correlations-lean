import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! A second moment argument for pairwise independent events in finite blocks. -/

open Filter Finset MeasureTheory
namespace PPC.Dense

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma miss_bound (I : Finset ι) (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (hi : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → μ.real (A i ∩ A j) = μ.real (A i) * μ.real (A j))
    {S : Set Ω} (hs : MeasurableSet S) (hmiss : ∀ x ∈ S, ∀ i ∈ I, x ∉ A i) :
    μ.real S * (∑ i ∈ I, μ.real (A i)) ^ 2 ≤ ∑ i ∈ I, μ.real (A i) := by
  classical
  let M := ∑ i ∈ I, μ.real (A i)
  let F (x : Ω) := ∑ i ∈ I, (A i).indicator (1 : Ω → ℝ) x
  let G (p : ι × ι) := (A p.1 ∩ A p.2).indicator (1 : Ω → ℝ)
  have hf (i) (_ : i ∈ I) : Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm i)
  have hg (p) (_ : p ∈ I ×ˢ I) : Integrable (G p) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm p.1).inter (hm p.2))
  have hF : Integrable F μ := integrable_finsetSum I hf
  have hF₁ : ∫ x, F x ∂μ = M := by
    unfold F M
    rw [integral_finsetSum _ hf]
    simp only [integral_indicator_one (hm _)]
  have heq : (fun x => F x ^ 2) = fun x => ∑ p ∈ I ×ˢ I, G p x := by
    funext x
    unfold F
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : x ∈ A i <;> by_cases h' : x ∈ A j <;> simp [G, Set.indicator, h, h']
  have hF₂ : Integrable (fun x => F x ^ 2) μ := by rw [heq]; exact integrable_finsetSum _ hg
  have hsq : (∫ x, F x ^ 2 ∂μ) ≤ M ^ 2 + M := by
    rw [heq, integral_finsetSum _ hg, sum_product]
    unfold M G
    simp only [integral_indicator_one ((hm _).inter (hm _))]
    rw [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hii => ?_
    conv_rhs =>
      rhs
      rw [← sum_ite_eq_of_mem I i (fun _ => μ.real (A i)) hii]
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst j
      simp only [Set.inter_self, ↓reduceIte]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    · simp [hi i hii j hj hij, hij]
  have hS : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h := integral_mono ((hS.const_mul (M ^ 2)).add (hF.const_mul (2 * M)))
      (hF₂.add (integrable_const (M ^ 2))) fun x => by
    change M ^ 2 * S.indicator (1 : Ω → ℝ) x + 2 * M * F x ≤ F x ^ 2 + M ^ 2
    by_cases hx : x ∈ S
    · have hz : F x = 0 := sum_eq_zero fun i hii => Set.indicator_of_notMem (hmiss x hx i hii) _
      simp [hx, hz]
    · rw [Set.indicator_of_notMem hx]
      nlinarith only [sq_nonneg (F x - M)]
  have hu : μ.real Set.univ = 1 := by simp [measureReal_def]
  simp only [Pi.add_apply] at h
  rw [integral_add (hS.const_mul _) (hF.const_mul _), integral_add hF₂ (integrable_const _),
    integral_const_mul, integral_const_mul, integral_indicator_one hs, hF₁, integral_const,
    smul_eq_mul, hu] at h
  change μ.real S * M ^ 2 ≤ M
  linarith only [h, hsq]

private lemma harmonic_tail (L : ℕ) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ n, R < ∑ j ∈ Ico L n, c * (1 / (j + 1 : ℝ)) := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop L).and
    (ht.eventually (eventually_gt_atTop (R + c * ∑ j ∈ range L, (1 / (j + 1 : ℝ)))))).exists
  refine ⟨n, ?_⟩
  rw [← mul_sum, sum_Ico_eq_sub _ hn, mul_sub, lt_sub_iff_add_lt]
  exact h

lemma ae_block_hits [Countable ι] (A : ℕ → Finset ι) (E : ℕ → ι → Set Ω)
    (hm : ∀ j v, MeasurableSet (E j v))
    (hi : ∀ j v, v ∈ A j → ∀ k w, w ∈ A k → (j = k → v = w → False) →
      μ.real (E j v ∩ E k w) = μ.real (E j v) * μ.real (E k w))
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ j : ℕ in atTop, c * (1 / (j + 1 : ℝ)) ≤ ∑ v ∈ A j, μ.real (E j v)) :
    ∀ᵐ x ∂μ, ∃ᶠ j in atTop, ∃ v ∈ A j, x ∈ E j v := by
  classical
  simp only [frequently_atTop]
  refine ae_all_iff.mpr fun J => ae_iff.mpr ?_
  let S := {x | ¬ ∃ j ≥ J, ∃ v ∈ A j, x ∈ E j v}
  have hs : MeasurableSet S := by
    have he : S = (⋃ j ≥ J, ⋃ v ∈ A j, E j v)ᶜ := by ext; simp [S]
    rw [he]
    exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => hm j v).compl
  change μ S = 0
  rw [← measureReal_eq_zero_iff]
  by_contra hne
  have hp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hl.and (eventually_ge_atTop J))
  obtain ⟨n, hn⟩ := harmonic_tail L hc (1 / μ.real S)
  let I := (Ico L n).sigma A
  let F (p : Σ _ : ℕ, ι) := E p.1 p.2
  let M := ∑ p ∈ I, μ.real (F p)
  have hM : 1 / μ.real S < M := by
    unfold M I
    rw [sum_sigma]
    exact hn.trans_le (sum_le_sum fun j hj => (hL j (mem_Ico.mp hj).1).1)
  have hmiss : μ.real S * M ^ 2 ≤ M := by
    refine miss_bound I F (fun p => hm p.1 p.2) ?_ hs ?_
    · rintro ⟨j, v⟩ hj ⟨k, w⟩ hk hne
      exact hi j v (mem_sigma.mp hj).2 k w (mem_sigma.mp hk).2 (by
        rintro rfl rfl
        exact hne rfl)
    · rintro x hx ⟨j, v⟩ hj hv
      obtain ⟨hj', hv'⟩ := mem_sigma.mp hj
      exact hx ⟨j, (hL j (mem_Ico.mp hj').1).2, v, hv', hv⟩
  have hM0 : 0 < M := (by positivity : 0 < 1 / μ.real S).trans hM
  have hgt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hM) hM0
  linarith only [hmiss, hgt]

end PPC.Dense
