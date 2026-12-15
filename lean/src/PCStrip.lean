import PCStripOccupancy
import PCStripGeometry
import Mathlib.Tactic.FieldSimp

/-! A deterministic pair-count lower bound from a resonance on the last half-window. -/

open Finset

namespace PPC
noncomputable section

variable {d N : ℕ} {s δ : ℝ}

def stripConstant (d : ℕ) (s : ℝ) : ℝ :=
  (min s 1) ^ d / (8 * (1 + d * s))

theorem stripConstant_pos (d : ℕ) (hs : 0 < s) : 0 < stripConstant d s := by
  unfold stripConstant
  positivity

private theorem window_pairs_le (N : ℕ) (R : ℕ × ℕ → Prop) [DecidablePred R] :
    (∑ p ∈ Ioc (N / 2) N ×ˢ Ioc (N / 2) N, if R p then (1 : ℝ) else 0) ≤
      (∑ p ∈ pairs N, if R p then (1 : ℝ) else 0) + N := by
  let f (p : ℕ × ℕ) := if R p then (1 : ℝ) else 0
  have hsub : Ioc (N / 2) N ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hd : ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => ¬ p.1 ≠ p.2) = (Icc 1 N).diag := by
    rw [diag_eq_filter]
    ext p
    simp only [mem_filter, not_ne_iff]
  refine (sum_le_sum_of_subset_of_nonneg (product_subset_product hsub hsub)
    (f := f) (fun _ _ _ => by unfold f; split <;> norm_num)).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun p => p.1 ≠ p.2) f, hd]
  refine add_le_add le_rfl ?_
  refine (sum_le_card_nsmul _ f (1 : ℝ) (fun _ _ => by unfold f; split <;> norm_num)).trans ?_
  simp [Nat.card_Icc]

private theorem normalize_strip_bound {P : ℝ} (hs : 0 < s) (hN : 0 < N) (hδ : 0 < δ)
    (h : ((Ioc (N / 2) N).card : ℝ) ^ 2 * ((min s 1) ^ d / (N : ℝ)) ≤
      2 * (δ * (1 + d * s)) * (P + N)) :
    stripConstant d s / δ - 1 ≤ (1 / (N : ℝ)) * P := by
  have hw : (N : ℝ) / 2 ≤ ((Ioc (N / 2) N).card : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Nat.card_Ioc]
    exact_mod_cast (by omega : N ≤ (N - N / 2) * 2)
  have h' : (min s 1) ^ d * N / 4 ≤ 2 * (δ * (1 + d * s)) * (P + N) := calc
    _ = ((N : ℝ) / 2) ^ 2 * ((min s 1) ^ d / (N : ℝ)) := by
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
      (by positivity)).trans h
  rw [sub_le_iff_le_add, stripConstant]
  field_simp
  linarith only [h']

/-- A translated strip containing the last half of the sample forces many close
ordered pairs. The bound is uniform in the centre, scaling and sample size. -/
theorem closeCount_lower_of_strip {x : ℕ → Torus d} {θ : Fin d → ℝ}
    {h : Fin d → ℤ} {c : Circle} (hθ : Scaling θ) (hs : 0 < s) (hN : 0 < N)
    (hh : h ≠ 0) (hsize : ∀ i, |(h i : ℝ)| ≤ δ * (N : ℝ) ^ θ i)
    (hx : ∀ n ∈ Ioc (N / 2) N, ‖(∑ i, h i • x n i) - c‖ ≤ δ) :
    stripConstant d s / δ - 1 ≤ closeCount x θ s N := by
  classical
  have hδ : 0 < δ := by
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra! hz
      exact hh (funext hz)
    have hp : 0 < |(h i : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
    exact pos_of_mul_pos_left (hp.trans_le (hsize i)) (by positivity)
  let R (p : ℕ × ℕ) := ∀ i, dist (x p.1 i) (x p.2 i) < s / (N : ℝ) ^ θ i
  have hr : 0 < δ * (1 + d * s) := by positivity
  have hoc := Strip.occupancy (Ioc (N / 2) N) (fun n => Strip.box θ s N (x n))
    (fun n => Strip.measurableSet_box θ s N (x n))
    (fun n => Strip.volume_box hθ hs hN (x n))
    (fun n hn => Strip.box_subset_band hs hδ hN hsize (hx n hn))
    (by positivity) (Strip.volume_band hh c hr.le) (by positivity) R
    (fun _ _ => Strip.close_of_inter)
  exact normalize_strip_bound hs hN hδ
    (hoc.trans (mul_le_mul_of_nonneg_left (window_pairs_le N R) (by positivity)))

end
end PPC
