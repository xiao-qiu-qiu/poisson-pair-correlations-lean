import PCTwinBase
import PCResonance
import Mathlib.Tactic.FinCases

/-! Two simultaneous resonances concentrate the last half of a slowly perturbed sequence. -/

open MeasureTheory Filter Finset

namespace PPC
noncomputable section

private def slowSample (B j : ℕ) := (B * 16 ^ j) ^ 2

private def slowFreq (p : ℕ × ℕ) : Fin 2 → ℤ := ![(p.1 : ℤ), (p.2 : ℤ)]

private lemma slowSample_tendsto {B : ℕ} (hB : 0 < B) :
    Tendsto (slowSample B) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => 16 ^ j)
  · intro j
    have h : 16 ^ j ≤ B * 16 ^ j := le_mul_of_one_le_left (by positivity) hB
    exact h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 16)

private lemma slowSample_log {B j : ℕ} (hB : 0 < B) (hj : Real.log B ≤ j) :
    Real.log (slowSample B j) ≤ (2 * (1 + Real.log 16)) * j := by
  unfold slowSample
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith

private lemma slowFreq_ne_zero {p : ℕ × ℕ} (hp : 0 < p.1) : slowFreq p ≠ 0 := by
  intro he
  have hz : (p.1 : ℤ) = 0 := congrFun he 0
  omega

private lemma slowFreq_le {p : ℕ × ℕ} {B j : ℕ} {δ : ℝ}
    (hB : 16 ≤ δ * B) (h₁ : p.1 ≤ 16 * 16 ^ j) (h₂ : p.2 ≤ 16 * 16 ^ j) :
    ∀ i, |(slowFreq p i : ℝ)| ≤ δ * (slowSample B j : ℝ) ^ (1 / 2 : ℝ) := by
  have hs : (slowSample B j : ℝ) ^ (1 / 2 : ℝ) = B * (16 : ℝ) ^ j := by
    unfold slowSample
    push_cast
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  intro i
  rw [hs, ← mul_assoc]
  refine le_trans (b := 16 * (16 : ℝ) ^ j) ?_ (mul_le_mul_of_nonneg_right hB (by positivity))
  fin_cases i
  · change |((p.1 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact_mod_cast h₁
  · change |((p.2 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact_mod_cast h₂

private lemma slow_identity (v : ℕ → ℤ) (α : Torus 2) (p : ℕ × ℕ) (n N : ℕ) :
    (∑ i, slowFreq p i • points (near v) 0 α n i) - v N • (p.2 • α 1) =
      n • (p.1 • α 0 + p.2 • α 1) + (v n - v N) • (p.2 • α 1) := by
  rw [Fin.sum_univ_two]
  change (p.1 : ℤ) • ((n : ℤ) • α 0 + 0) + (p.2 : ℤ) • (((n : ℤ) + v n) • α 1 + 0) -
    v N • (p.2 • α 1) = _
  rw [sub_smul]
  simp only [add_zero, ← natCast_zsmul, add_smul, smul_add, ← mul_smul,
    mul_comm (p.1 : ℤ), mul_comm (p.2 : ℤ)]
  abel

private lemma slow_strip {v : ℕ → ℤ} {α : Torus 2} {p : ℕ × ℕ}
    {B j : ℕ} {K δ ρ σ : ℝ}
    (hB : 0 < B) (hj : 0 < j) (hlog : Real.log B ≤ j) (hK : 0 < K)
    (hρδ : (B : ℝ) ^ 2 * ρ ≤ δ / 2)
    (hσδ : K * (2 * (1 + Real.log 16)) * σ ≤ δ / 2)
    (hv : ∀ n ∈ Ioc (slowSample B j / 2) (slowSample B j),
      |(v n : ℝ) - (v (slowSample B j) : ℝ)| ≤ K * Real.log (slowSample B j))
    (ht : α ∈ twin p.1 p.2 (ρ / ((16 ^ j : ℕ) : ℝ) ^ 2) (σ / j)) :
    ∀ n ∈ Ioc (slowSample B j / 2) (slowSample B j),
      ‖(∑ i, slowFreq p i • points (near v) 0 α n i) -
        v (slowSample B j) • (p.2 • α 1)‖ ≤ δ := by
  intro n hn
  have hnN : (n : ℝ) ≤ slowSample B j := by exact_mod_cast (mem_Ioc.mp hn).2
  have hmain : ‖n • (p.1 • α 0 + p.2 • α 1)‖ ≤ δ / 2 := by
    calc
      _ ≤ (n : ℝ) * ‖p.1 • α 0 + p.2 • α 1‖ := norm_nsmul_le
      _ ≤ (slowSample B j : ℝ) * (ρ / ((16 ^ j : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hnN ht.1.le (norm_nonneg _) (by positivity)
      _ = (B : ℝ) ^ 2 * ρ := by
        unfold slowSample
        push_cast
        rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := hρδ
  have herr : ‖(v n - v (slowSample B j)) • (p.2 • α 1)‖ ≤ δ / 2 := by
    have hosc := (hv n hn).trans (mul_le_mul_of_nonneg_left (slowSample_log hB hlog) hK.le)
    calc
      _ ≤ ‖v n - v (slowSample B j)‖ * ‖p.2 • α 1‖ := norm_zsmul_le _ _
      _ = |(v n : ℝ) - (v (slowSample B j) : ℝ)| * ‖p.2 • α 1‖ := by
        rw [← Int.norm_cast_real, Real.norm_eq_abs, Int.cast_sub]
      _ ≤ K * ((2 * (1 + Real.log 16)) * j) * (σ / j) :=
        mul_le_mul hosc ht.2.le (norm_nonneg _) ((abs_nonneg _).trans hosc)
      _ = K * (2 * (1 + Real.log 16)) * σ := by
        rw [← mul_assoc, mul_assoc _ (j : ℝ), mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := hσδ
  rw [slow_identity]
  exact (norm_add_le _ _).trans ((add_le_add hmain herr).trans_eq (add_halves _))

private lemma slow_width {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ C * r ≤ δ / 2 := by
  refine ⟨min (1 / 4) (δ / 2 / C), by positivity, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right _ _

/-- The two resonances give a strip of arbitrary width on the last half-window.
The multiplier `B` controls the frequencies while the two widths control the errors. -/
theorem slow_diverges_of_twin
    (h : ∀ ρ σ : ℝ, 0 < ρ → ρ < 1/2 → 0 < σ → σ < 1/2 →
      ∀ᵐ α : Torus 2, ∃ᶠ j : ℕ in atTop, ∃ p : ℕ × ℕ,
        0 < p.1 ∧ p.1 ≤ 16 * 16 ^ j ∧ p.2 ≤ 16 * 16 ^ j ∧
        α ∈ twin p.1 p.2 (ρ / ((16 ^ j : ℕ) : ℝ) ^ 2) (σ / j))
    {v : ℕ → ℤ} (hv : Slow v) :
    ∀ᵐ α : Torus 2, Diverges (points (near v) 0 α) (fun _ => 1/2) := by
  have hθ : Scaling (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    constructor
    · intro i; norm_num
    · rw [Fin.sum_univ_two]; norm_num
  refine (ae_hasStrips (points (near v) 0) _ ?_).mono (fun _ hx => hx.diverges hθ)
  obtain ⟨K, hK, hosc⟩ := hv
  intro δ hδ
  obtain ⟨B, hB⟩ := exists_nat_gt (16 / δ)
  have hB0 : 0 < B := by exact_mod_cast (show 0 < (B : ℝ) from (by positivity : 0 < 16 / δ).trans hB)
  have hsize : 16 ≤ δ * B := by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hB).le
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  obtain ⟨ρ, hρ, hρ', hρδ⟩ := slow_width hδ (by positivity : 0 < (B : ℝ) ^ 2)
  obtain ⟨σ, hσ, hσ', hσδ⟩ :=
    slow_width hδ (by positivity : 0 < K * (2 * (1 + Real.log 16)))
  have hlim := slowSample_tendsto hB0
  have hlog : ∀ᶠ j : ℕ in atTop, Real.log B ≤ j :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h ρ σ hρ hρ' hσ hσ'] with α hα
  apply hlim.frequently
  refine (hα.and_eventually ((eventually_gt_atTop 0).and
    (hlog.and (hlim.eventually hosc)))).mono ?_
  rintro j ⟨⟨p, hp, h₁, h₂, ht⟩, hj, hjB, hvj⟩
  exact ⟨slowFreq p, v (slowSample B j) • (p.2 • α 1), slowFreq_ne_zero hp,
    slowFreq_le hsize h₁ h₂, slow_strip hB0 hj hjB hK hρδ hσδ hvj ht⟩

end
end PPC
