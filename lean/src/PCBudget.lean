import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exponent budget for the restricted tenth moment. -/

open Real Filter Finset
open scoped Topology

namespace PPC
noncomputable section

theorem scalar_threshold_lt : 5 * exp 1 * log 5 / 3 - 1 < 6.292 := by
  have hlog : log 5 < 1.60945 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.60945) 12)
    norm_num [sum_range_succ, Nat.factorial]
  have h := mul_lt_mul_of_pos_left hlog (exp_pos 1)
  linarith only [h, exp_one_lt_d9]

namespace Scalar

def momentExponent (c : ℝ) := 25 * (c/5) - 9 - 5 * c * log (c/5)

theorem budget {C : ℝ} (hC : 5 * exp 1 * log 5 / 3 - 1 < C) :
    ∃ c : ℝ, exp 1 < c ∧ c < 3 ∧ -3*C + 1 + momentExponent c < -5 := by
  have he : 0 < exp 1 := exp_pos _
  have hb : -3*C + 1 + momentExponent (exp 1) < -5 := by
    rw [momentExponent, log_div he.ne' (by norm_num), log_exp]
    linarith
  have hc : ContinuousAt (fun c => -3*C + 1 + momentExponent c) (exp 1) := by
    unfold momentExponent
    fun_prop (disch := positivity)
  have hi : ∀ᶠ c : ℝ in 𝓝[>] (exp 1), exp 1 < c := self_mem_nhdsWithin
  have hu : ∀ᶠ c : ℝ in 𝓝[>] (exp 1), c < 3 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds exp_one_lt_three)
  have hg : ∀ᶠ c : ℝ in 𝓝[>] (exp 1), -3*C + 1 + momentExponent c < -5 :=
    eventually_nhdsWithin_of_eventually_nhds (hc.eventually (gt_mem_nhds hb))
  exact (hi.and (hu.and hg)).exists

theorem budget_powers {C c : ℝ} (hc : exp 1 < c)
    (hm : -3*C + 1 + momentExponent c < -5) :
    ∃ t : ℝ, 1 < t ∧ c - 1 - c * log c ≤ -t ∧
      -3*C + 1 + momentExponent c ≤ -(5*t) := by
  have hpos := (exp_pos 1).trans hc
  have hlog : 1 < log c := by rwa [lt_log_iff_exp_lt hpos]
  refine ⟨min (c * (log c - 1) + 1) ((3*C - 1 - momentExponent c)/5), ?_, ?_, ?_⟩
  · exact lt_min (lt_add_of_pos_left _ (mul_pos hpos (sub_pos.mpr hlog))) (by linarith)
  · linarith [min_le_left (c * (log c - 1) + 1) ((3*C - 1 - momentExponent c)/5)]
  · linarith [min_le_right (c * (log c - 1) + 1) ((3*C - 1 - momentExponent c)/5)]

end Scalar
end
end PPC
