import PCAmplify
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Height estimates from the one-coordinate incidence bound. -/

open Finset

namespace PPC
noncomputable section

variable {ι : Type*} {d : ℕ}

theorem height_one_le (q : ℚ) : 1 ≤ (height q : ℝ) := by
  exact_mod_cast (le_max_of_le_right q.den_pos : 1 ≤ height q)

def ht (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :=
  height (diff a p i / diff a q i)

def weight (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :=
  (ht a p q i : ℝ)⁻¹

def powerWeight (δ : ℝ) (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :=
  ((ht a p q i : ℝ) ^ (1 + δ))⁻¹

def full (a : ℕ → Fin d → ℤ) (N : ℕ) : ℝ :=
  ∑ p ∈ pairs N, ∑ q ∈ pairs N, ∏ i, weight a p q i

theorem ht_one_le (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :
    1 ≤ (ht a p q i : ℝ) := height_one_le _

theorem weight_nn (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :
    0 ≤ weight a p q i := by unfold weight; positivity

theorem weight_le_one (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ) (i : Fin d) :
    weight a p q i ≤ 1 := inv_le_one_of_one_le₀ (ht_one_le _ _ _ _)

theorem full_nn (a : ℕ → Fin d → ℤ) (N : ℕ) : 0 ≤ full a N :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => weight_nn _ _ _ _

theorem mass_le_full (a : ℕ → Fin d → ℤ) (N Y : ℕ) : mass a N Y ≤ full a N := by
  refine sum_le_sum fun p _ => sum_le_sum fun q _ =>
    prod_le_prod₀ (fun _ _ => cut_nonneg' _ _) fun i _ => ?_
  unfold cut
  split
  · exact le_rfl
  · exact weight_nn _ _ _ _

theorem dyadic_moment (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : Finset ι) (H : ι → ℕ) (K : ℝ), 0 ≤ K →
      (∀ p ∈ s, 1 ≤ H p) →
      (∀ X : ℕ, 1 ≤ X → (∑ p ∈ s, if H p ≤ X then (1 : ℝ) else 0) ≤ K * X) →
      ∑ p ∈ s, ((H p : ℝ) ^ (1 + δ))⁻¹ ≤ D * K := by
  let r := ((2 : ℝ) ^ δ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ)
  refine ⟨2 * (1 - r)⁻¹, by have := sub_pos.mpr hr'; positivity, ?_⟩
  intro s H K hK hpos hcount
  let f := fun (j : ℕ) (p : ι) =>
    (if H p ≤ 2^(j+1) then (1 : ℝ) else 0) * (((2:ℝ)^j) ^ (1+δ))⁻¹
  have hn (j p) : 0 ≤ f j p := by unfold f; split <;> positivity
  let n := s.sup H + 1
  have hp (p) (h : p ∈ s) : ((H p : ℝ) ^ (1 + δ))⁻¹ ≤ ∑ j ∈ range n, f j p := by
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hpos p h) (show 1 < (2:ℕ) by decide)
    have hjn : j < n :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := j)) (hj.trans ((le_sup h).trans (Nat.le_succ _)))
    apply le_trans _ (single_le_sum (f := fun i => f i p) (fun i _ => hn i p)
      (mem_range.mpr hjn))
    unfold f
    rw [ite_eq_left_iff.mpr (fun h => (h hj'.le).elim), one_mul]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj) (by positivity))
  refine le_trans (sum_le_sum hp) ?_
  rw [sum_comm]
  have hj (j : ℕ) : ∑ p ∈ s, f j p ≤ (2 * K) * r ^ j := by
    unfold f
    rw [← sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (hcount (2^(j+1)) (one_le_pow₀ (by decide)))
      (by positivity)) ?_
    apply le_of_eq
    push_cast
    rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j : ℝ) δ, Real.rpow_mul_natCast (by norm_num), pow_succ]
    unfold r
    rw [inv_pow]
    field_simp
  refine le_trans (sum_le_sum (fun i _ => hj i)) ?_
  rw [← mul_sum]
  have hg : ∑ j ∈ range n, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hr']
    exact (summable_geometric_of_lt_one hr.le hr').sum_le_tsum _ (fun i _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * K)).trans_eq (by ring)

def Incidence (K : ℝ) : Prop :=
  ∀ a : ℕ → ℤ, Function.Injective a → ∀ N X : ℕ, 1 ≤ N → 1 ≤ X →
    (∑ p ∈ pairs N, ∑ q ∈ pairs N,
      if height (((a p.1-a p.2 : ℤ) : ℚ) / ((a q.1-a q.2 : ℤ) : ℚ)) ≤ X
      then (1:ℝ) else 0) ≤ K * (N:ℝ)^3 * X

def Moment (a : ℕ → Fin d → ℤ) (δ D : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, ∑ i, powerWeight δ a p q i) ≤ D * (N:ℝ)^3

theorem moment_of_incidence {K : ℝ} (hK : 0 < K) (hI : Incidence K)
    {a : ℕ → Fin d → ℤ} (ha : CoordInj a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ Moment a δ D := by
  obtain ⟨B, hB, hb⟩ := dyadic_moment (ι := (ℕ × ℕ) × (ℕ × ℕ)) δ hδ
  refine ⟨(d + 1 : ℝ) * (B * K), by positivity, ?_⟩
  intro N hN
  have hi (i : Fin d) :
      ∑ p ∈ pairs N, ∑ q ∈ pairs N, powerWeight δ a p q i ≤ B * (K * (N:ℝ)^3) := by
    have h := hb (pairs N ×ˢ pairs N) (fun u => ht a u.1 u.2 i) (K * (N:ℝ)^3)
      (by positivity) (fun _ _ => le_max_of_le_right (Rat.den_pos _)) (by
        intro X hX
        rw [sum_product]
        exact hI (fun n => a n i) (ha i) N X hN hX)
    rw [sum_product] at h
    exact h
  rw [show (∑ p ∈ pairs N, ∑ q ∈ pairs N, ∑ i, powerWeight δ a p q i) =
    ∑ i, ∑ p ∈ pairs N, ∑ q ∈ pairs N, powerWeight δ a p q i from by
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun _ _ => sum_comm]
  refine le_trans (sum_le_sum (fun i _ => hi i)) ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  nlinarith [show 0 ≤ B * (K * (N:ℝ)^3) by positivity]

private theorem two_coords (hd : 2 ≤ d) (a : ℕ → Fin d → ℤ) (p q : ℕ × ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (Z : ℝ) (hZ : 1 ≤ Z)
    (i : Fin d) (hi : Z ≤ ht a p q i) :
    ∏ j, weight a p q j ≤ (Z ^ (1/2:ℝ))⁻¹ * ∑ j, powerWeight δ a p q j := by
  obtain ⟨j,hji⟩ : ∃ j : Fin d, j ≠ i := by
    have hcard : 1 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    have := Fintype.one_lt_card_iff_nontrivial.mp hcard
    exact exists_ne i
  have hs : ({i,j} : Finset (Fin d)) ⊆ univ := subset_univ _
  have hprod := prod_le_prod_of_subset_of_le_one₀ hs
    (fun l _ => weight_nn a p q l) (fun l _ _ => weight_le_one a p q l)
  rw [prod_pair hji.symm] at hprod
  have haux (k l : Fin d) (hkl : ht a p q k ≤ ht a p q l) (hl : Z ≤ ht a p q l) :
      weight a p q k * weight a p q l ≤ (Z ^ (1/2:ℝ))⁻¹ * ∑ j, powerWeight δ a p q j := by
    have hk := ht_one_le a p q k
    have hl' := ht_one_le a p q l
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f := powerWeight δ a p q) (fun t _ => by unfold powerWeight; positivity) (mem_univ k))
      (by positivity))
    unfold weight powerWeight
    rw [← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [Real.rpow_add (by linarith : 0 < (ht a p q k:ℝ)), Real.rpow_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ (ht a p q l:ℝ) ^ (1/2:ℝ) * (ht a p q l:ℝ) ^ (1/2:ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (by linarith) hl (by norm_num))
          ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkl) hδ.le).trans
            (Real.rpow_le_rpow_of_exponent_le hl' hδ')) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith), show (1/2:ℝ)+1/2=1 by norm_num,
                        Real.rpow_one]
  rcases le_total (ht a p q i) (ht a p q j) with hij | hji'
  · exact hprod.trans (haux i j hij (hi.trans (by exact_mod_cast hij)))
  · rw [mul_comm] at hprod
    exact hprod.trans (haux j i hji' hi)

theorem full_le_moment (hd : 2 ≤ d) {a : ℕ → Fin d → ℤ} {δ D : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) (hm : Moment a δ D) (N : ℕ) (hN : 1 ≤ N) :
    full a N ≤ D * (N:ℝ)^3 := by
  refine le_trans (sum_le_sum fun p _ => sum_le_sum fun q _ => ?_) (hm N hN)
  let i : Fin d := ⟨0, by omega⟩
  simpa using two_coords hd a p q δ hδ hδ' 1 le_rfl i (ht_one_le a p q i)

theorem full_le_truncated (hd : 2 ≤ d) {a : ℕ → Fin d → ℤ} (ha : CoordInj a)
    {δ D : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hm : Moment a δ D)
    (N Y : ℕ) (hN : 1 ≤ N) (hY : 1 ≤ Y) :
    full a N ≤ mass a N Y + ((Y:ℝ) ^ (1/2:ℝ))⁻¹ * (D * (N:ℝ)^3) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm N hN) (by positivity)))
  unfold full mass
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  by_cases h : ∀ i, ht a p q i ≤ Y
  · refine le_add_of_le_of_nonneg (le_of_eq (prod_congr rfl fun i _ => ?_))
      (sum_nonneg fun _ _ => by unfold powerWeight; positivity)
    unfold cut
    rw [ite_eq_left ⟨div_ne_zero (diff_ne ha hp i) (diff_ne ha hq i), h i⟩]
    rfl
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine le_add_of_nonneg_of_le (kernel_nonneg _ _ _) ?_
  rw [← mul_sum]
  exact two_coords hd a p q δ hδ hδ' Y (by exact_mod_cast hY) i (by exact_mod_cast hi.le)

end
end PPC
