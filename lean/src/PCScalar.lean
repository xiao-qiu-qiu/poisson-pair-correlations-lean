import PCScalarProb
import PCJoint

/-! The scalar sufficient exponent, with deterministic phases and offset. -/

open MeasureTheory Finset Filter Real

namespace PPC
namespace Scalar

variable {a : ℕ → Fin 1 → ℤ} {θ : Fin 1 → ℝ}

private theorem energy_one (a : ℕ → Fin 1 → ℤ) (N : ℕ) :
    energy (fun n => a n 0) N = energy a N := by
  have he (x y : Fin 1 → ℤ) : x = y ↔ x 0 = y 0 := by
    simp only [funext_iff, Fin.forall_fin_one]
  unfold energy
  simp only [he, Pi.sub_apply]

private theorem samples_one (a : ℕ → Fin 1 → ℤ) (b : ℕ → Torus 1)
    (γ : Torus 1) (hθ : Scaling θ) {l u : Fin 1 → ℚ} (hlu : ∀ i, l i < u i) :
    ∀ᶠ N : ℕ in atTop, ∃ y : Circle, ∀ α : Param,
      samples (liftDiff (points a b α) γ) θ (qbox l u) N =
        arcCount (fun n => a n 0) (fun n => b n 0) N (boxVol l u) y α := by
  have hs : θ 0 = 1 := by simpa using hθ.2
  have hw : boxVol l u = (u 0:ℝ) - l 0 := by simp [boxVol]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max (-2 * (l 0:ℝ)) (2 * (u 0:ℝ))))] with N hN
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hN
  let m : Circle := ((((l 0:ℝ) + u 0) / (2*N) : ℝ) : Circle)
  refine ⟨m + γ 0, fun α => ?_⟩
  rw [samples, arcCount, hw]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  let z := points a b α p.1 0 - points a b α p.2 0
  have h := scaled_interval_arc (z - γ 0) (by exact_mod_cast hlu 0 : (l 0:ℝ) < u 0) hl hu
  have he : dist (z - γ 0) m = dist z (m + γ 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  change _ ↔ dist (z - γ 0) m < _ at h
  rw [he] at h
  simp only [qbox, Set.mem_ofPred_eq, Fin.forall_fin_one, hs, rpow_one, Set.indicator,
    Metric.mem_ball, Pi.one_apply]
  exact if_congr h rfl rfl

theorem scalar_box (ha : CoordInj a) {C : ℝ}
    (hC : 5 * exp 1 * log 5 / 3 - 1 < C) (he : EnergyBound a C)
    (b : ℕ → Torus 1) (γ : Torus 1) (hθ : Scaling θ)
    (l u : Fin 1 → ℚ) (hlu : ∀ i, l i < u i) (ε : ℝ) (hε : 0 < ε) :
    ∃ t K : ℝ, 1 < t ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      volume.real {α | ε ≤ |samples (liftDiff (points a b α) γ) θ (qbox l u) N -
        boxVol l u|} ≤ K / (log N)^t := by
  have he' : EnergyBound (fun n => a n 0) C := by
    simpa only [EnergyBound, energy_one] using he
  have hw : 0 < boxVol l u := prod_pos fun i _ => sub_pos.mpr (by exact_mod_cast hlu i)
  obtain ⟨t,K,ht,hK,h⟩ := arc_probability (ha 0) hC he' (fun n => b n 0) hw hε
  refine ⟨t,K,ht,hK,?_⟩
  filter_upwards [h, samples_one a b γ hθ hlu] with N hN hsample
  obtain ⟨y,hy⟩ := hsample
  simp_rw [hy]
  exact hN y

end Scalar

theorem scalar_poisson {a : ℕ → Fin 1 → ℤ} (ha : CoordInj a) {C : ℝ}
    (hC : 5 * exp 1 * log 5 / 3 - 1 < C) (he : EnergyBound a C)
    (b : ℕ → Torus 1) (γ : Torus 1) {θ : Fin 1 → ℝ} (hθ : Scaling θ) :
    ∀ᵐ α : Torus 1, Poisson (points a b α) γ θ :=
  poisson_of_probability a b γ hθ (Scalar.scalar_box ha hC he b γ hθ)

theorem scalar_6292 {a : ℕ → Fin 1 → ℤ} (ha : CoordInj a) (he : EnergyBound a 6.292)
    (b : ℕ → Torus 1) (γ : Torus 1) :
    ∀ᵐ α : Torus 1, Poisson (points a b α) γ (fun _ => 1) :=
  scalar_poisson ha scalar_threshold_lt he b γ ⟨fun _ => one_pos, by simp⟩

end PPC
