import PCFejerSandwich

/-! Uniform trigonometric majorants and minorants for shrinking circle intervals. -/

open Filter
namespace PPC

private theorem fejer_degree {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ 3 ≤ η * ((M : ℝ) * δ)^2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (3 / (η * δ^2)))
  obtain ⟨hm, he⟩ := max_lt_iff.mp hM
  refine ⟨M, Nat.cast_pos.mp (by linarith : 0 < (M : ℝ)), ?_⟩
  have h1 := (div_lt_iff₀ (by positivity : 0 < η * δ^2)).mp he
  have h2 := mul_le_mul_of_nonneg_right (by nlinarith : (M : ℝ) ≤ M^2)
    (by positivity : 0 ≤ η * δ^2)
  linarith

/-- Both degrees and coefficient bounds are uniform in the centre. The sandwich
holds pointwise, including at both endpoints of the open ball. -/
theorem exists_trig_sandwich {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : Circle, ∃ lo hi : ℤ → ℂ,
        (∀ h, ‖lo h‖ ≤ B / N) ∧ (∀ h, ‖hi h‖ ≤ B / N) ∧
        ‖lo 0 - (w / N : ℝ)‖ ≤ ε / N ∧
        ‖hi 0 - (w / N : ℝ)‖ ≤ ε / N ∧
        ∀ t, trigEval (K * N) lo t ≤
            (Metric.ball x (w / (2 * N))).indicator (1 : Circle → ℝ) t ∧
          (Metric.ball x (w / (2 * N))).indicator (1 : Circle → ℝ) t ≤
            trigEval (K * N) hi t := by
  let δ := min (w / 4) (ε / 4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδw : δ < w / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let η := min (1 / 2) (ε / (8 * (w / 2 + δ)))
  have hη : 0 < η := by unfold η; positivity
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have he : 2 * δ + 4 * η * (w / 2 + δ) ≤ ε := by
    have h1 : δ ≤ ε / 4 := min_le_right _ _
    have h2 : η ≤ ε / (8 * (w / 2 + δ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨M, hM, hsize⟩ := fejer_degree hδ hη
  refine ⟨M + M, by omega, 4 * (w / 2 + δ), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (w + 2 * δ))]
    with N hN
  intro x
  have hn : 0 < (N : ℝ) := by linarith
  have hd : 0 < δ / N := by positivity
  have hr : δ / N < w / (2 * N) := by
    field_simp
    linarith
  have hr2 : w / (2 * N) + δ / N < 1 / 2 := by field_simp; linarith
  have hsize' : 3 ≤ η * (((M * N : ℕ) : ℝ) * (δ / N))^2 := by
    rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hn.ne']
    exact hsize
  obtain ⟨k⟩ := Fejer.kernels (Nat.mul_pos hM (Nat.cast_pos.mp hn)) hd hη hsize'
  obtain ⟨lo, hi, hl, hu, hl0, hu0, hs⟩ := k.sandwich hd hη hη2 hr hr2 x
  have hv : 4 * (w / (2 * N) + δ / N) = 4 * (w / 2 + δ) / N := by field_simp
  have hc : 2 * (w / (2 * N)) = w / N := by field_simp
  have he' : 2 * (δ / N) + 4 * η * (w / (2 * N) + δ / N) ≤ ε / N := by
    field_simp
    linarith
  rw [hc] at hl0 hu0
  rw [add_mul M]
  exact ⟨lo, hi, fun h => (hl h).trans_eq hv, fun h => (hu h).trans_eq hv,
    hl0.trans he', hu0.trans he', hs⟩

end PPC
