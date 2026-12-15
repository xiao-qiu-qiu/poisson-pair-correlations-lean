import PCVariance
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecificLimits.Normed

/-! Repeated hits from a harmonic lower bound and a decaying covariance error. -/

open MeasureTheory Finset Filter
open scoped Topology

namespace PPC
namespace Recurrence

private lemma dyadic_mass {m : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ j : ℕ, 1 ≤ j → c / (j : ℝ) ≤ m j) {J : ℕ} (hJ : 1 ≤ J) (L : ℕ) :
    (L : ℝ) * (c / 2) ≤ ∑ j ∈ Ico J (2 ^ L * J), m j := by
  induction L with
  | zero => simp
  | succ L ih =>
    let B := 2 ^ L * J
    have hJB : J ≤ B := Nat.le_mul_of_pos_left J (by positivity)
    have hB : 0 < B := hJ.trans hJB
    have hstep : c / 2 ≤ ∑ j ∈ Ico B (2 * B), m j := by
      calc
        _ = ∑ _j ∈ Ico B (2 * B), c / (2 * (B : ℝ)) := by
          rw [sum_const, Nat.card_Ico, show 2 * B - B = B by omega, nsmul_eq_mul]
          field_simp
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hl, hu⟩ := mem_Ico.mp hj
          have hj' : 1 ≤ j := hB.trans_le hl
          exact (div_le_div_of_nonneg_left hc.le (by positivity)
            (by exact_mod_cast hu.le)).trans (hm j hj')
    rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul]
    change _ ≤ ∑ j ∈ Ico J (2 * B), m j
    rw [← Ico_union_Ico_eq_Ico hJB (by omega), sum_union]
    · exact add_le_add ih hstep
    · exact disjoint_left.mpr fun j h₁ h₂ =>
        (mem_Ico.mp h₁).2.not_ge (mem_Ico.mp h₂).1

variable (S : ℕ → Finset (ℕ × ℕ)) (A : ℕ → (ℕ × ℕ) → Set (Torus 2))

private lemma cov_sum_comm (j k : ℕ) :
    (∑ p ∈ S j, ∑ q ∈ S k, cov volume (A j p) (A k q)) =
      ∑ q ∈ S k, ∑ p ∈ S j, cov volume (A k q) (A j p) := by
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [cov, cov, Set.inter_comm, mul_comm]

private lemma cov_bound {K r : ℝ} (hK : 0 < K) (hr0 : 0 < r) (hr1 : r < 1)
    (hcov : ∀ j k : ℕ, 1 ≤ j → j ≤ k →
      (∑ p ∈ S j, ∑ q ∈ S k, cov volume (A j p) (A k q)) ≤
        (if j = k then ∑ p ∈ S j, volume.real (A j p) else 0) + K * r ^ j)
    {J : ℕ} (hJ : 1 ≤ J) (B : Finset ℕ) (hB : ∀ j ∈ B, J ≤ j) :
    (∑ x ∈ B.sigma S, ∑ y ∈ B.sigma S, cov volume (A x.1 x.2) (A y.1 y.2)) ≤
      (∑ j ∈ B, ∑ p ∈ S j, volume.real (A j p)) + (B.card : ℝ) ^ 2 * (K * r ^ J) := by
  have he (j : ℕ) (hj : j ∈ B) : K * r ^ j ≤ K * r ^ J :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (hB j hj)) hK.le
  simp_rw [sum_sigma]
  calc
    _ ≤ ∑ j ∈ B, ∑ k ∈ B, ((if j = k then ∑ p ∈ S j, volume.real (A j p) else 0) +
          K * r ^ J) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      rcases le_or_gt j k with hjk | hkj
      · exact (hcov j k (hJ.trans (hB j hj)) hjk).trans (add_le_add le_rfl (he j hj))
      · rw [cov_sum_comm S A j k]
        have h := hcov k j (hJ.trans (hB k hk)) hkj.le
        rw [ite_eq_right hkj.ne] at h
        rw [ite_eq_right hkj.ne']
        exact h.trans (add_le_add le_rfl (he k hk))
    _ = _ := by
      simp_rw [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [sum_congr (s₂ := B) (g := fun j => ∑ p ∈ S j, volume.real (A j p)) rfl
        (fun j hj => by rw [ite_eq_left hj])]
      ring

private lemma small_error {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : ℝ) (hK : 0 < K)
    (L : ℕ) :
    ∀ᶠ J : ℕ in atTop, ((Ico J (2 ^ L * J)).card : ℝ) ^ 2 * (K * r ^ J) ≤ 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1).const_mul
    (((2 : ℝ) ^ L) ^ 2 * K)
  filter_upwards [h.eventually_lt_const (show ((2 : ℝ) ^ L) ^ 2 * K * 0 < 1 by simp)]
    with J hJ
  calc
    _ ≤ ((2 : ℝ) ^ L * J) ^ 2 * (K * r ^ J) := by
      have hcard : (Ico J (2 ^ L * J)).card ≤ 2 ^ L * J := by simp [Nat.card_Ico]
      gcongr
      exact_mod_cast hcard
    _ = ((2 : ℝ) ^ L) ^ 2 * K * ((J : ℝ) ^ 2 * r ^ J) := by ring
    _ ≤ _ := hJ.le

end Recurrence

open Recurrence

/-- Even if different events at the same scale overlap, the summed covariance
bound suffices to force infinitely many scales with a hit. -/
theorem ae_frequently_of_cov (S : ℕ → Finset (ℕ × ℕ))
    (A : ℕ → (ℕ × ℕ) → Set (Torus 2)) {c K r : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hr0 : 0 < r) (hr1 : r < 1)
    (hmeas : ∀ j, ∀ p ∈ S j, MeasurableSet (A j p))
    (hm : ∀ j : ℕ, 1 ≤ j → c / (j : ℝ) ≤ ∑ p ∈ S j, volume.real (A j p))
    (hcov : ∀ j k : ℕ, 1 ≤ j → j ≤ k →
      (∑ p ∈ S j, ∑ q ∈ S k, cov volume (A j p) (A k q)) ≤
        (if j = k then ∑ p ∈ S j, volume.real (A j p) else 0) + K * r ^ j) :
    ∀ᵐ α : Torus 2, ∃ᶠ j : ℕ in atTop, ∃ p ∈ S j, α ∈ A j p := by
  simp only [frequently_atTop]
  refine ae_all_iff.mpr fun N => ae_iff.mpr ?_
  let E := {α : Torus 2 | ¬ ∃ j ≥ N, ∃ p ∈ S j, α ∈ A j p}
  change volume E = 0
  rw [← measureReal_eq_zero_iff]
  by_contra hne
  have he : 0 < volume.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  -- First choose the number of doublings, then move the whole interval into the tail.
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (2 / volume.real E) / (c / 2))
  obtain ⟨J, hNJ, hJ, herr⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 1).and (small_error hr0 hr1 K hK L))).exists
  let B := Ico J (2 ^ L * J)
  let I := B.sigma S
  let F (x : Σ _ : ℕ, ℕ × ℕ) := A x.1 x.2
  let M := ∑ x ∈ I, volume.real (F x)
  have hM : max 1 (2 / volume.real E) < M := by
    unfold M I
    rw [sum_sigma]
    exact ((div_lt_iff₀ (by positivity : 0 < c / 2)).mp hL).trans_le
      (dyadic_mass hc hm hJ L)
  obtain ⟨hM₁, hM₂⟩ := max_lt_iff.mp hM
  have hM₀ : 0 < M := zero_lt_one.trans hM₁
  have hmiss : E ⊆ {α | M ≤ |hits I F α - M|} := by
    intro α hα
    have hz : hits I F α = 0 := by
      refine sum_eq_zero fun x hx => Set.indicator_of_notMem ?_ _
      obtain ⟨hj, hp⟩ := mem_sigma.mp hx
      exact fun ha => hα ⟨x.1, hNJ.trans (mem_Ico.mp hj).1, x.2, hp, ha⟩
    change M ≤ |hits I F α - M|
    rw [hz, zero_sub, abs_neg, abs_of_pos hM₀]
  have hupper : M ^ 2 * volume.real E ≤ M + 1 := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hmiss) (sq_nonneg M)).trans ?_
    refine (finite_chebyshev (μ := volume) I F
      (fun x hx => hmeas _ _ (mem_sigma.mp hx).2) hM₀.le).trans ?_
    refine (cov_bound S A hK hr0 hr1 hcov hJ B (fun j hj => (mem_Ico.mp hj).1)).trans ?_
    unfold M I
    rw [sum_sigma]
    exact add_le_add le_rfl herr
  have hlower := mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hM₂) hM₀
  linarith only [hupper, hlower, hM₁]

end PPC
