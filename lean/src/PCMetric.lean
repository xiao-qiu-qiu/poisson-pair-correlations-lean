import PCWindow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! From logarithmic probability bounds to simultaneous convergence on rational boxes. -/

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace PPC
namespace MetricStep
noncomputable section

variable {d : ℕ} {θ : Fin d → ℝ}

private def grid (c : ℝ) (j : ℕ) := ⌈c ^ j⌉₊

private lemma grid_top {c : ℝ} (hc : 1 < c) : Tendsto (grid c) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hc)

private lemma grid_growth {c r : ℝ} (hc : 1 < c) (hcr : c < r) :
    ∀ᶠ j : ℕ in atTop, (grid c (j + 1) : ℝ) ≤ r * grid c j := by
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hr : 0 < r := hc₀.trans hcr
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop (1 / (r - c))]
    with j hj
  calc
    _ ≤ c ^ (j + 1) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ r * c ^ j := by
      rw [pow_succ]
      nlinarith only [(div_le_iff₀ (sub_pos.mpr hcr)).mp hj]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hr.le

private lemma ae_limit (f : Torus d → ℕ → ℝ) (v : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ α : Torus d, ∀ᶠ n in atTop, |f α n - v| < ε) :
    ∀ᵐ α : Torus d, Tendsto (f α) atTop (𝓝 v) := by
  have hall : ∀ᵐ α : Torus d, ∀ k : ℕ, ∀ᶠ n in atTop, |f α n - v| < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k => h _ (by positivity)
  filter_upwards [hall] with α hα
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hα k] with n hn
  rw [Real.dist_eq]
  exact hn.trans hk

/-- For each tolerance the exponent may be chosen independently. -/
private lemma ae_grid (f : Torus d → ℕ → ℝ) (v : ℝ)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ C K : ℝ, 1 < C ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      volume.real {α | ε ≤ |f α N - v|} ≤ K / Real.log N ^ C)
    {c : ℝ} (hc : 1 < c) :
    ∀ᵐ α : Torus d, Tendsto (fun j => f α (grid c j)) atTop (𝓝 v) := by
  apply ae_limit
  intro ε hε
  obtain ⟨C, K, hC, hK, hbad⟩ := hp ε hε
  let bad (j : ℕ) := {α : Torus d | ε ≤ |f α (grid c j) - v|}
  have hlog := Real.log_pos hc
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hsum : Summable (fun j => volume.real (bad j)) := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_rpow.mpr hC).mul_left (K / Real.log c ^ C)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(grid_top hc).eventually hbad, eventually_gt_atTop (0 : ℕ)] with j hj hj₀
    have h : (j : ℝ) * Real.log c ≤ Real.log (grid c j) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (Nat.le_ceil _)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    calc
      _ ≤ K / Real.log (grid c j) ^ C := hj
      _ ≤ K / ((j : ℝ) * Real.log c) ^ C := by
        exact div_le_div_of_nonneg_left hK.le (by positivity)
          (Real.rpow_le_rpow (by positivity) h (zero_lt_one.trans hC).le)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hlog.le]
        ring
  have hfin : ∑' j, volume (bad j) ≠ ∞ := by
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with α hα
  exact hα.mono fun j hj => lt_of_not_ge hj

private def fits (l u L U : Fin d → ℚ) (r : ℝ) : Prop :=
  ∀ i, (L i : ℝ) < r * l i ∧ r * u i < (U i : ℝ)

private lemma fits_near_one {l u L U : Fin d → ℚ}
    (hl : ∀ i, L i < l i) (hu : ∀ i, u i < U i) :
    ∀ᶠ r : ℝ in 𝓝 1, fits l u L U r := by
  unfold fits
  refine eventually_all.mpr fun i => ?_
  have h₁ : (L i : ℝ) < 1 * l i := by rw [one_mul]; exact_mod_cast hl i
  have h₂ : 1 * (u i : ℝ) < U i := by rw [one_mul]; exact_mod_cast hu i
  exact ((tendsto_id.mul_const (l i : ℝ)).eventually_const_lt h₁).and
    ((tendsto_id.mul_const (u i : ℝ)).eventually_lt_const h₂)

private lemma scaled_mem {l u L U : Fin d → ℚ} {r : ℝ} {N M : ℕ}
    (hθ : Scaling θ) (hN : 0 < N) (hNM : N ≤ M) (hr : (M : ℝ) ≤ r * N)
    (hfit : ∀ a : ℝ, 1 ≤ a → a ≤ r → fits l u L U a)
    {x : Fin d → ℝ} (hx : (fun i => (N : ℝ) ^ θ i * x i) ∈ qbox l u) :
    (fun i => (M : ℝ) ^ θ i * x i) ∈ qbox L U := by
  have hN' : 0 < (N : ℝ) := by positivity
  have hq : 1 ≤ (M : ℝ) / N := (one_le_div hN').mpr (by exact_mod_cast hNM)
  intro i
  have hθi : θ i ≤ 1 := (single_le_sum (f := θ) (fun k _ => (hθ.1 k).le)
    (mem_univ i)).trans_eq hθ.2
  let a := ((M : ℝ) / N) ^ θ i
  have ha : 1 ≤ a := Real.one_le_rpow hq (hθ.1 i).le
  have har : a ≤ r := by
    refine (Real.rpow_le_rpow_of_exponent_le hq hθi).trans ?_
    rw [Real.rpow_one]
    exact (div_le_iff₀ hN').mpr hr
  have he : (M : ℝ) ^ θ i * x i = a * ((N : ℝ) ^ θ i * x i) := by
    unfold a
    rw [Real.div_rpow (by positivity) hN'.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN' _).ne']
  obtain ⟨hl, hu⟩ := hfit a ha har i
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  change (L i : ℝ) < (M : ℝ) ^ θ i * x i ∧ (M : ℝ) ^ θ i * x i < U i
  rw [he]
  exact ⟨hl.trans (mul_lt_mul_of_pos_left (hx i).1 ha₀),
    (mul_lt_mul_of_pos_left (hx i).2 ha₀).trans hu⟩

open scoped Classical in
private lemma samples_le {l u L U : Fin d → ℚ} {r : ℝ} {N M : ℕ}
    (z : ℕ × ℕ → Fin d → ℝ) (hθ : Scaling θ)
    (hN : 0 < N) (hNM : N ≤ M) (hr : (M : ℝ) ≤ r * N)
    (hfit : ∀ a : ℝ, 1 ≤ a → a ≤ r → fits l u L U a) :
    samples z θ (qbox l u) N ≤ r * samples z θ (qbox L U) M := by
  have hp : pairs N ⊆ pairs M := by
    intro p h
    have hs : Icc 1 N ⊆ Icc 1 M := Icc_subset_Icc_right hNM
    exact filter_subset_filter _ (product_subset_product hs hs) h
  have hM : 0 < M := hN.trans_le hNM
  have hdiv : 1 / (N : ℝ) ≤ r * (1 / (M : ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hr
  unfold samples
  rw [← mul_assoc]
  refine mul_le_mul hdiv ?_ (sum_nonneg fun _ _ => by split <;> norm_num)
    ((by positivity : 0 ≤ 1 / (N : ℝ)).trans hdiv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by split <;> norm_num))
  refine sum_le_sum fun p _ => ?_
  split
  · next hx =>
      have hm := scaled_mem hθ hN hNM hr hfit (x := z p) hx
      rw [ite_eq_left hm]
  · split <;> norm_num

private lemma volume_near (l u : Fin d → ℚ) :
    Tendsto (fun t : ℚ => boxVol (fun i => l i + t) (fun i => u i - t))
      (𝓝 0) (𝓝 (boxVol l u)) := by
  have h : Continuous (fun t : ℚ => boxVol (fun i => l i + t) (fun i => u i - t)) := by
    simp only [boxVol, Rat.cast_add, Rat.cast_sub]
    exact continuous_finsetProd _ fun i _ =>
      (continuous_const.sub Rat.continuous_coe_real).sub (continuous_const.add Rat.continuous_coe_real)
  simpa using h.tendsto 0

private lemma brackets {l u : Fin d → ℚ} (hlu : ∀ i, l i < u i)
    {a b : ℝ} (ha : a < boxVol l u) (hb : boxVol l u < b) :
    ∃ li ui lo uo : Fin d → ℚ, (∀ i, li i < ui i) ∧ (∀ i, lo i < uo i) ∧
      ∃ r : ℝ, 1 < r ∧ r * a < boxVol li ui ∧ r * boxVol lo uo < b ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ r → fits li ui l u q) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ r → fits l u lo uo q) := by
  have hsmall : ∀ᶠ t : ℚ in 𝓝 0, ∀ i, l i + t < u i - t := by
    refine eventually_all.mpr fun i => ?_
    have h := eventually_lt_nhds (show 0 < (u i - l i) / 2 by linarith [hlu i])
    filter_upwards [h] with t ht
    linarith
  have houter : ∀ᶠ t : ℚ in 𝓝 0, boxVol (fun i => l i - t) (fun i => u i + t) < b := by
    have hneg : Tendsto (fun t : ℚ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℚ))
    simpa only [Function.comp_def, sub_neg_eq_add, ← sub_eq_add_neg] using
      ((volume_near l u).comp hneg).eventually_lt_const hb
  obtain ⟨t, ht, hin, hv, hw⟩ :=
    (hsmall.and (((volume_near l u).eventually_const_lt ha).and houter)).exists_gt
  let li (i : Fin d) := l i + t
  let ui (i : Fin d) := u i - t
  let lo (i : Fin d) := l i - t
  let uo (i : Fin d) := u i + t
  have h₁ : ∀ᶠ q : ℝ in 𝓝 1, fits li ui l u q :=
    fits_near_one (fun i => lt_add_of_pos_right _ ht) (fun i => sub_lt_self _ ht)
  have h₂ : ∀ᶠ q : ℝ in 𝓝 1, fits l u lo uo q :=
    fits_near_one (fun i => sub_lt_self _ ht) (fun i => lt_add_of_pos_right _ ht)
  have h₃ : ∀ᶠ q : ℝ in 𝓝 1, q * a < boxVol li ui :=
    (tendsto_id.mul_const a).eventually_lt_const (by rw [one_mul]; exact hv)
  have h₄ : ∀ᶠ q : ℝ in 𝓝 1, q * boxVol lo uo < b :=
    (tendsto_id.mul_const _).eventually_lt_const (by rw [one_mul]; exact hw)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp ((h₁.and h₂).and (h₃.and h₄))
  let r := 1 + δ / 2
  have hr : 1 < r := by unfold r; linarith
  have hdist : ∀ q : ℝ, 1 ≤ q → q ≤ r → dist q 1 < δ := by
    intro q hq hqr
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq)]
    unfold r at hqr
    linarith
  obtain ⟨_, hv', hw'⟩ := hnear (hdist r hr.le le_rfl)
  refine ⟨li, ui, lo, uo, hin, ?_, r, hr, hv', hw', ?_, ?_⟩
  · exact fun i => (sub_lt_self _ ht).trans ((hlu i).trans (lt_add_of_pos_right _ ht))
  · exact fun q hq hqr => (hnear (hdist q hq hqr)).1.1
  · exact fun q hq hqr => (hnear (hdist q hq hqr)).1.2

private lemma interpolate {li ui l u lo uo : Fin d → ℚ} {a b r c : ℝ}
    (z : ℕ × ℕ → Fin d → ℝ) (hθ : Scaling θ) (hc : 1 < c) (hcr : c < r)
    (ha : r * a < boxVol li ui) (hb : r * boxVol lo uo < b)
    (hi : ∀ q : ℝ, 1 ≤ q → q ≤ r → fits li ui l u q)
    (ho : ∀ q : ℝ, 1 ≤ q → q ≤ r → fits l u lo uo q)
    (hin : Tendsto (fun j => samples z θ (qbox li ui) (grid c j)) atTop (𝓝 (boxVol li ui)))
    (hout : Tendsto (fun j => samples z θ (qbox lo uo) (grid c j)) atTop (𝓝 (boxVol lo uo))) :
    ∀ᶠ N : ℕ in atTop, a < samples z θ (qbox l u) N ∧ samples z θ (qbox l u) N < b := by
  have hr : 0 < r := zero_lt_one.trans (hc.trans hcr)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp <| (grid_growth hc hcr).and <|
    ((grid_top hc).eventually_gt_atTop 0).and <|
    (hin.eventually_const_lt ha).and ((hout.const_mul r).eventually_lt_const hb)
  filter_upwards [eventually_ge_atTop (grid c j₀)] with N hN
  obtain ⟨j, hj, h₁, h₂⟩ := (grid_top hc).exists_le_lt_succ hN
  obtain ⟨hg, hpos, hlow, _⟩ := hj₀ j hj
  have hupp := (hj₀ (j + 1) (by omega)).2.2.2
  have hleft : (N : ℝ) ≤ r * grid c j := (Nat.cast_le.mpr h₂.le).trans hg
  have hright : (grid c (j + 1) : ℝ) ≤ r * N :=
    hg.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hr.le)
  constructor
  · exact lt_of_mul_lt_mul_left
      (hlow.trans_le (samples_le z hθ hpos h₁ hleft hi)) hr.le
  · exact (samples_le z hθ (hpos.trans_le h₁) h₂.le hright ho).trans_lt hupp

end
end MetricStep

open MetricStep

/-- A common full-measure set for all rational boxes. The probability exponent
may depend on both the box and the tolerance. -/
theorem ae_samples_tendsto {d : ℕ} {θ : Fin d → ℝ}
    (z : Torus d → ℕ × ℕ → Fin d → ℝ) (hθ : Scaling θ)
    (hp : ∀ l u : Fin d → ℚ, (∀ i, l i < u i) → ∀ ε : ℝ, 0 < ε →
      ∃ C K : ℝ, 1 < C ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
        volume.real {α | ε ≤ |samples (z α) θ (qbox l u) N - boxVol l u|} ≤
          K / (Real.log N) ^ C) :
    ∀ᵐ α : Torus d, ∀ l u : Fin d → ℚ, (∀ i, l i < u i) →
      Tendsto (samples (z α) θ (qbox l u)) atTop (𝓝 (boxVol l u)) := by
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun u => ae_all_iff.mpr fun hlu => ?_
  apply ae_limit
  intro ε hε
  obtain ⟨li, ui, lo, uo, hli, hlo, r, hr, ha, hb, hi, ho⟩ :=
    brackets hlu (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
  obtain ⟨c, hc, hcr⟩ := exists_between hr
  have hin := ae_grid (fun α => samples (z α) θ (qbox li ui)) _ (hp li ui hli) hc
  have hout := ae_grid (fun α => samples (z α) θ (qbox lo uo)) _ (hp lo uo hlo) hc
  filter_upwards [hin, hout] with α hα hα'
  filter_upwards [interpolate (z α) hθ hc hcr ha hb hi ho hα hα'] with N hN
  exact abs_sub_lt_iff.mpr ⟨by linarith [hN.2], by linarith [hN.1]⟩

end PPC
