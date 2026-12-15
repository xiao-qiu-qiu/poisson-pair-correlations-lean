import PCSaving
import PCLiftDefs
import PCWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proper coordinate supports gain a power of the sample size. -/

open Finset Filter Real

namespace PPC
noncomputable section
variable {d : ℕ} {a : ℕ → Fin d → ℤ}

private theorem prod_le_factor (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s) : ∏ j ∈ s, x j ≤ x i := by
  simpa using prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hi)
    (fun j _ => hx j) (fun j _ _ => hx' j)

theorem mixed_product (x w : Fin d → ℝ) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ η)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    (∏ i, (x i + w i)) - ∏ i, x i ≤ (∏ i, w i) + 2^d * η * ∑ i, w i := by
  classical
  rw [sub_le_iff_le_add, Finset.prod_add]
  have hh (s : Finset (Fin d)) :
      (∏ i ∈ s, x i) * (∏ i ∈ univ \ s, w i) ≤
      (if s = ∅ then ∏ i, w i else 0) + η * (∑ i, w i) +
      (if s = univ then ∏ i, x i else 0) := by
    have hn := mul_nonneg hη (sum_nonneg (s := univ) (fun i _ => hw i))
    have hp := prod_nonneg (s := univ) (fun i _ => hx i)
    by_cases h : s = ∅
    · subst s
      simp only [prod_empty, one_mul, sdiff_empty, ite_true]
      exact (le_add_of_nonneg_right hn).trans (le_add_of_nonneg_right (by split <;> order))
    by_cases h' : s = univ
    · rw [ite_eq_right h, ite_eq_left h', zero_add, h']
      simpa using le_add_of_nonneg_left (a := ∏ i, x i) hn
    rw [ite_eq_right h, ite_eq_right h', zero_add, add_zero]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (mt (fun hn => Subset.antisymm (subset_univ s) hn) h')
    exact mul_le_mul ((prod_le_factor x hx (fun l => (hx' l).trans hη') hi).trans (hx' i))
      ((prod_le_factor w hw hw' hj).trans (single_le_sum (fun l _ => hw l) (mem_univ j)))
      (prod_nonneg fun _ _ => hw _) hη
  refine (sum_le_sum (s := univ.powerset) (fun s _ => hh s)).trans_eq ?_
  simp [sum_add_distrib, mul_assoc]

private theorem small_weight {N : ℕ} (hN : 1 ≤ N) (a : ℕ → Fin d → ℤ)
    (p q : ℕ × ℕ) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    weight a p q i ≤ (N:ℝ)^δ * powerWeight δ a p q i + (N:ℝ)⁻¹ := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := ht_one_le a p q i
  unfold weight powerWeight
  rcases le_total (ht a p q i : ℝ) (N:ℝ) with hl | hl
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [rpow_add (by linarith : (0:ℝ) < ht a p q i), rpow_one]
    have h' := rpow_le_rpow (by positivity) hl hδ.le
    have hh : (0:ℝ) < ht a p q i := by linarith
    field_simp
    exact h'
  · exact le_add_of_nonneg_of_le (by positivity) (inv_anti₀ (by linarith) hl)

theorem pairs_card (N : ℕ) : (pairs N).card = N * (N - 1) := by
  have h : pairs N = (Icc 1 N).offDiag := by ext p; simp [pairs, and_assoc]
  rw [h, offDiag_card]
  simp [Nat.card_Icc, Nat.mul_sub]

theorem single_weight_sum {δ D : ℝ} (hδ : 0 < δ) (hm : Moment a δ D)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, ∑ i, weight a p q i) ≤
      (D + d) * (N:ℝ)^3 * (N:ℝ)^δ := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  refine le_trans (sum_le_sum fun p _ => sum_le_sum fun q _ =>
    sum_le_sum fun i _ => small_weight hN a p q i hδ) ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hc : ((pairs N).card:ℝ) ≤ (N:ℝ)^2 := by
    rw [pairs_card]
    exact_mod_cast (show N*(N-1) ≤ N^2 by rw [sq]; gcongr; omega)
  calc
    _ ≤ (N:ℝ)^δ * (D * N^3) + d * ((N:ℝ)^2 * (N^2 * (N:ℝ)⁻¹)) := by
      gcongr
      exact hm N hN
    _ = D * (N:ℝ)^3 * (N:ℝ)^δ + d * (N:ℝ)^3 := by field_simp
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_rpow hN' hδ.le))

theorem common_power {θ : Fin d → ℝ} (hθ : Scaling θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ i, 2 * δ < θ i := by
  have h : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, 2 * δ < θ i := by
    rw [eventually_all]
    intro i
    exact (continuous_const.mul continuous_id).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hθ.1 i : (2:ℝ)*0 < θ i))
  have hpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  have hle : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ ≤ 1/2 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  exact (hpos.and (hle.and h)).exists

theorem rad_small {θ : Fin d → ℝ} {l u : Fin d → ℚ}
    (hlu : ∀ i, l i < u i) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, 2 * δ < θ i) :
    ∀ᶠ N : ℕ in atTop, ∀ i, 0 < rad l u θ N i ∧ rad l u θ N i < 1/2 ∧
      2 * rad l u θ N i ≤ ((N:ℝ)^δ)⁻¹ ^ 2 := by
  rw [eventually_all]
  intro i
  have hu : 0 < (u i:ℝ) - l i := sub_pos.mpr (by exact_mod_cast hlu i)
  have ht := (tendsto_rpow_atTop (sub_pos.mpr (hd i))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((u i:ℝ) - l i)),
    eventually_gt_atTop (1:ℕ)] with N h hN
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have he : 2 * rad l u θ N i ≤ ((N:ℝ)^δ)⁻¹ ^ 2 := by
    change (u i:ℝ) - l i ≤ (N:ℝ) ^ (θ i - 2*δ) at h
    rw [rpow_sub hN0, mul_comm 2 δ, rpow_mul hN0.le, rpow_ofNat] at h
    unfold rad
    field_simp at h ⊢
    exact h
  have hs := inv_lt_one_of_one_lt₀ (one_lt_rpow hN' hδ)
  have hpos : 0 < ((N:ℝ)^δ)⁻¹ := by positivity
  exact ⟨by unfold rad; positivity, by nlinarith, he⟩

theorem prod_rad {θ : Fin d → ℝ} (hθ : Scaling θ) (l u : Fin d → ℚ)
    {N : ℕ} (hN : 0 < N) :
    ∏ i, (2 * rad l u θ N i) = boxVol l u / (N:ℝ) := by
  have hp : (0:ℝ) < N := by positivity
  unfold rad boxVol
  simp_rw [show ∀ x y : ℝ, 2 * (x / (2*y)) = x/y from fun x y => by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]]
  rw [prod_div_distrib, ← Real.rpow_sum_of_pos hp, hθ.2, Real.rpow_one]

end
end PPC
