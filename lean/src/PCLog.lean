import PCLogCurvature
import PCLogCount

/-! The logarithmic perturbation above the transition has energy saving exponent
`C` for every `0 < C < A - 1`. In particular `C = A / 2` beats one. -/

open Real Filter

namespace PPC

theorem energyBound_near_perturb_of_lt {A C : ℝ} (hA : 2 < A)
    (hC : 0 < C) (hCA : C < A - 1) :
    EnergyBound (near (perturb A)) C := by
  obtain ⟨B, hB, bound⟩ := LogTransition.rectangle_bound hA
  let δ := C / (A - 1)
  have ha : 0 < A - 1 := hC.trans hCA
  have hd : 0 < δ := div_pos hC ha
  have hd' : δ < 1 := (div_lt_one ha).mpr hCA
  have he : (A - 1) * δ = C := mul_div_cancel₀ C ha.ne'
  have hp := sub_pos.mpr hd'
  refine ⟨4 * (B ^ δ / (1 - δ) ^ 3), by positivity, ?_⟩
  filter_upwards [bound,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)]
    with N hrect hN
  have hl := log_pos hN
  have h := LogTransition.energy_of_rectangles (zero_lt_one.trans hN)
    (rpow_pos_of_pos hl (A - 1)) hB hd hd' hrect
  rwa [← Real.rpow_mul hl.le, he] at h

theorem energyBound_near_perturb {A : ℝ} (hA : 2 < A) :
    ∃ C : ℝ, 1 < C ∧ EnergyBound (near (perturb A)) C :=
  ⟨A / 2, by linarith, energyBound_near_perturb_of_lt hA (by linarith) (by linarith)⟩

end PPC
