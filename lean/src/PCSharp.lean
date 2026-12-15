import PCDense
import PCStrip
import PCEnd
import PCLift
import PCResonance

/-! The sharp logarithmic endpoint for the repeated-coordinate sequence. -/

open Filter Finset MeasureTheory
namespace PPC

private lemma repeated_energy {d : ℕ} (hd : 2 ≤ d) (u : ℕ → ℕ) (N : ℕ) :
    energy (fun n (_ : Fin d) => (u n : ℤ)) N = energy (fun n => (u n : ℤ)) N := by
  unfold energy
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have he : (fun _ : Fin d => (u p.1 : ℤ)) - (fun _ => (u p.2 : ℤ)) =
      (fun _ => (u q.1 : ℤ)) - (fun _ => (u q.2 : ℤ)) ↔
      (u p.1 : ℤ) - u p.2 = (u q.1 : ℤ) - u q.2 :=
    ⟨fun h => congrFun h ⟨0, by omega⟩, fun h => funext fun _ => h⟩
  simp only [he]

private lemma repeated_strips {d : ℕ} {θ : Fin d → ℝ} (hd : 2 ≤ d) (hθ : Scaling θ)
    {u : ℕ → ℕ} (hu : StrictMono u) {K : ℝ} (hK : 0 < K)
    (hg : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ K * n * Real.log n) :
    ∀ᵐ α : Torus d, HasStrips (points (fun n _ => (u n : ℤ)) 0 α) θ := by
  apply ae_hasStrips
  intro δ hδ
  let η := min δ (δ / K)
  have hη : 0 < η := lt_min hδ (div_pos hδ hK)
  have hk : K * η ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  filter_upwards [ae_dense_strip hd hθ η hη] with α hα
  refine (hα.and_eventually (hg.and (eventually_gt_atTop 1))).mono ?_
  rintro N ⟨⟨h, hh, hb, hw⟩, hN, hn⟩
  refine ⟨h, 0, hh, fun i => (hb i).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)), ?_⟩
  intro n hmem
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have hpos : 0 < N := by omega
  have hl : (u n : ℝ) ≤ K * N * Real.log N :=
    (Nat.cast_le.mpr (hu.monotone (mem_Ioc.mp hmem).2)).trans hN
  have he : (∑ i, h i • points (fun m _ => (u m : ℤ)) 0 α n i) =
      (u n : ℤ) • ∑ i, h i • α i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [points, Pi.zero_apply, add_zero]
    exact smul_comm _ _ _
  rw [sub_zero, he]
  calc
    _ ≤ ‖(u n : ℤ)‖ * ‖∑ i, h i • α i‖ := norm_zsmul_le _ _
    _ ≤ (K * N * Real.log N) * (η / ((N : ℝ) * Real.log N)) := by
      rw [← Int.norm_cast_real, Real.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
      exact mul_le_mul hl hw (norm_nonneg _) (by positivity)
    _ = K * η := by field_simp
    _ ≤ δ := hk

/-- One increasing sequence works simultaneously in every dimension at least two. -/
theorem sharp_endpoint :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, 0 < u n) ∧ ∀ d : ℕ, 2 ≤ d →
      CoordInj (fun n (_ : Fin d) => (u n : ℤ)) ∧
      EnergyBound (fun n (_ : Fin d) => (u n : ℤ)) 1 ∧
      ∀ θ : Fin d → ℝ, Scaling θ → ∀ᵐ α : Torus d,
        Diverges (points (fun n _ => (u n : ℤ)) 0 α) θ := by
  obtain ⟨u, hu, hpos, ⟨K, hK, hg⟩, C, hC, hE⟩ := exists_endpoint_sequence
  refine ⟨u, hu, hpos, fun d hd => ⟨?_, ⟨C, hC, ?_⟩, ?_⟩⟩
  · intro i m n h
    exact hu.injective (Int.ofNat_inj.mp h)
  · filter_upwards [hE] with N hn
    rw [repeated_energy hd]
    exact hn
  · intro θ hθ
    filter_upwards [repeated_strips hd hθ hu hK hg] with α hx
    exact hx.diverges hθ

end PPC
