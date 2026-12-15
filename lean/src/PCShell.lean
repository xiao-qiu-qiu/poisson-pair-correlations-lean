import PCShellMass
import PCTwinCov
import PCDet

/-! Covariance of primitive twin strips, summed over two geometric shells. -/

open Finset MeasureTheory
namespace PPC.Shell

variable {j j' : ℕ} {p q : ℕ × ℕ} {ρ σ : ℝ}

theorem S_subset (j : ℕ) :
    S j ⊆ Icc (R j) (16 * R j) ×ˢ Icc (R j) (16 * R j) := by
  intro p hp
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, _⟩ := mem_S.mp hp
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁.le, h₂⟩, mem_Icc.mpr ⟨h₃.le, h₄⟩⟩

/-- Parallel primitive labels in these disjoint shells coincide. -/
theorem parallel_eq (hjj' : j ≤ j') (hp : p ∈ S j) (hq : q ∈ S j')
    (hd : detAbs p q = 0) : j = j' ∧ p = q := by
  obtain ⟨⟨hp₁, hp₂⟩, _, hpc⟩ := mem_S.mp hp
  obtain ⟨⟨hq₁, _⟩, _, hqc⟩ := mem_S.mp hq
  rw [detAbs, abs_eq_zero, sub_eq_zero] at hd
  have he : q.1 * p.2 = p.1 * q.2 := by exact_mod_cast hd
  have ha : p.1 ∣ q.1 := hpc.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ q.2)
  have hb : q.1 ∣ p.1 := hqc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ p.2)
  have h₁ := Nat.dvd_antisymm ha hb
  rw [← h₁] at he
  have h₂ := Nat.eq_of_mul_eq_mul_left ((R_pos j).trans hp₁) he
  refine ⟨?_, Prod.ext h₁ h₂⟩
  by_contra hne
  have hstep : 16 * R j ≤ R j' := by
    rw [show 16 * R j = R (j + 1) by simp [R, pow_succ, mul_comm]]
    exact R_mono (lt_of_le_of_ne hjj' hne)
  exact (not_lt.mpr (hp₂.trans hstep)) (h₁.symm ▸ hq₁)

private lemma pair_cov (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hσ : 0 < σ) (hσ2 : σ < 1 / 2)
    (hj : 1 ≤ j) (hjj' : j ≤ j') (hp : p ∈ S j) (hq : q ∈ S j') :
    cov volume (A ρ σ j p) (A ρ σ j' q) ≤
      (if j = j' then (if q = p then volume.real (A ρ σ j p) else 0) else 0) +
      32 * (ρ / (R j : ℝ)^2) * (ρ / (R j' : ℝ)^2) * detWeight p q := by
  by_cases hd : detAbs p q = 0
  · obtain ⟨rfl, rfl⟩ := parallel_eq hjj' hp hq hd
    rw [ite_eq_left rfl, ite_eq_left rfl, cov, Set.inter_self]
    have hw := detWeight_nonneg p p
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hr, hr2, hs, hs2⟩ := widths hρ hρ2 hσ hσ2 hj
  obtain ⟨hr', hr2', hs', hs2'⟩ := widths hρ hρ2 hσ hσ2 (hj.trans hjj')
  obtain ⟨⟨hp₁, _⟩, ⟨hp₂, _⟩, _⟩ := mem_S.mp hp
  obtain ⟨⟨hq₁, _⟩, ⟨hq₂, _⟩, _⟩ := mem_S.mp hq
  refine (twin_cov_le (p := p) (q := q) ((R_pos j).trans hp₁) ((R_pos j).trans hp₂)
    ((R_pos j').trans hq₁) ((R_pos j').trans hq₂) hd hr hr2 hr' hr2' hs hs2 hs' hs2').trans ?_
  apply le_add_of_nonneg_left
  split_ifs <;> positivity

private lemma cov_sum (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hσ : 0 < σ) (hσ2 : σ < 1 / 2)
    (hj : 1 ≤ j) (hjj' : j ≤ j') :
    (∑ p ∈ S j, ∑ q ∈ S j', cov volume (A ρ σ j p) (A ρ σ j' q)) ≤
      (if j = j' then m ρ σ j else 0) +
      32 * (ρ / (R j : ℝ)^2) * (ρ / (R j' : ℝ)^2) *
        (∑ p ∈ S j, ∑ q ∈ S j', detWeight p q) := by
  refine le_trans (sum_le_sum fun p hp => sum_le_sum fun q hq =>
    pair_cov hρ hρ2 hσ hσ2 hj hjj' hp hq) ?_
  simp only [sum_add_distrib, ← mul_sum]
  apply add_le_add_left
  by_cases he : j = j'
  · subst j'
    simp only [ite_true, m]
    exact sum_le_sum fun p hp => by simp [hp]
  · simp [he]

private lemma scale_cancel (j j' : ℕ) (ρ D : ℝ) :
    32 * (ρ / (R j : ℝ)^2) * (ρ / (R j' : ℝ)^2) *
        (D * (R j : ℝ)^2 * (R j' : ℝ)^2 / (R j : ℝ) ^ (1 / 3 : ℝ)) =
      32 * ρ ^ 2 * D * ((16 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ j := by
  have hr := R_pos j
  have hr' := R_pos j'
  have he : (R j : ℝ) ^ (1 / 3 : ℝ) = ((16 : ℝ) ^ (1 / 3 : ℝ)) ^ j := by
    unfold R
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
  rw [inv_pow, ← he]
  field_simp

/-- Harmonic mass and geometric covariance error, uniformly in the larger scale. -/
theorem bounds (hρ : 0 < ρ) (hρ2 : ρ < 1/2) (hσ : 0 < σ) (hσ2 : σ < 1/2) :
    ∃ c K r : ℝ, 0 < c ∧ 0 < K ∧ 0 < r ∧ r < 1 ∧
      (∀ j : ℕ, 1 ≤ j → c / j ≤ m ρ σ j) ∧
      (∀ j j' : ℕ, 1 ≤ j → j ≤ j' →
        (∑ p ∈ S j, ∑ q ∈ S j', cov volume (A ρ σ j p) (A ρ σ j' q)) ≤
          (if j = j' then m ρ σ j else 0) + K * r ^ j) := by
  obtain ⟨D, hD, hdet⟩ := det_bound
  refine ⟨128 * ρ * σ, 32 * ρ ^ 2 * D, ((16 : ℝ) ^ (1 / 3 : ℝ))⁻¹,
    by positivity, by positivity, by positivity,
    inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num)),
    fun _ hj => mass_lower hρ hρ2 hσ hσ2 hj, ?_⟩
  intro j j' hj hjj'
  have h := hdet (R_pos j) (R_mono hjj') (S_subset j) (S_subset j')
  refine (cov_sum hρ hρ2 hσ hσ2 hj hjj').trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (scale_cancel j j' ρ D)

end PPC.Shell
