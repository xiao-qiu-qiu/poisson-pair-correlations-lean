import PCDenseCount
import PCDenseHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin

/-! Disjoint families of primitive positive vectors in growing anisotropic boxes. -/

open Filter Finset
namespace PPC.Dense
noncomputable section
open scoped Classical

variable {d : ℕ} {θ : Fin (d + 2) → ℝ} {δ : ℝ}

private def rect (b : Fin (d + 2) → ℕ) :=
  (Fintype.piFinset fun i => Icc 1 (b i)).filter primitive

private lemma rect_lower (b : Fin (d + 2) → ℕ) :
    (∏ i, b i) ≤ 4 * (rect b).card := by
  let A := (Icc 1 (b 0) ×ˢ Icc 1 (b 1)).filter fun p => Nat.Coprime p.1 p.2
  let T := Fintype.piFinset fun i : Fin d => Icc 1 (b i.succ.succ)
  let join (p : (ℕ × ℕ) × (Fin d → ℕ)) : Fin (d + 2) → ℕ :=
    Fin.cons p.1.1 (Fin.cons p.1.2 p.2)
  have hc : (A ×ˢ T).card ≤ (rect b).card := by
    refine card_le_card_of_injOn join ?_ ?_
    · rintro ⟨⟨x, y⟩, v⟩ hp
      obtain ⟨ha, hv⟩ := mem_product.mp hp
      obtain ⟨hr, hcop⟩ := mem_filter.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp hr
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
        · simpa [join] using hx
        · simpa [join] using hy
        · simpa [join] using Fintype.mem_piFinset.mp hv k
      · change primitive (Fin.cons x (Fin.cons y v))
        simpa [primitive] using And.intro (show 0 < x from (mem_Icc.mp hx).1) hcop
    · rintro ⟨⟨x, y⟩, v⟩ _ ⟨⟨x', y'⟩, v'⟩ _ h
      simp only [join, Fin.cons_inj] at h
      simp [h.1, h.2.1, h.2.2]
  refine le_trans ?_ (Nat.mul_le_mul_left 4 hc)
  rw [card_product, ← mul_assoc, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  have ht : T.card = ∏ i : Fin d, b i.succ.succ := by simp [T, Nat.card_Icc]
  rw [ht]
  exact Nat.mul_le_mul_right _ (four_mul_coprime_pairs_card (b 0) (b 1))

private def vectors (θ : Fin (d + 2) → ℝ) (δ : ℝ) (N : ℕ) :=
  rect fun i => ⌊δ * (N : ℝ) ^ θ i⌋₊

private lemma vectors_mono (hθ : Scaling θ) (hδ : 0 < δ) : Monotone (vectors θ δ) := by
  intro M N hmn v hv
  obtain ⟨hb, hp⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hp⟩
  exact Icc_subset_Icc_right (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr hmn) (hθ.1 i).le) hδ.le))
    (Fintype.mem_piFinset.mp hb i)

private lemma vectors_upper (hθ : Scaling θ) (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    ((vectors θ δ N).card : ℝ) ≤ δ ^ (d + 2) * N := by
  unfold vectors rect
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  simp only [Fintype.card_piFinset, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_prod]
  calc
    _ ≤ ∏ i, δ * (N : ℝ) ^ θ i :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => Nat.floor_le (by positivity))
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← Real.rpow_sum_of_pos (by positivity), hθ.2, Real.rpow_one]

private lemma vectors_lower (hθ : Scaling θ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (δ / 2) ^ (d + 2) / 4 * N ≤ ((vectors θ δ N).card : ℝ) := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ i, 2 ≤ δ * (N : ℝ) ^ θ i := by
    refine eventually_all.mpr fun i => ?_
    exact (((tendsto_rpow_atTop (hθ.1 i)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hδ).eventually (eventually_ge_atTop 2)
  filter_upwards [he, eventually_gt_atTop 0] with N hn hN
  have hf (i) : δ / 2 * (N : ℝ) ^ θ i ≤ (⌊δ * (N : ℝ) ^ θ i⌋₊ : ℝ) := by
    linarith only [hn i, Nat.lt_floor_add_one (δ * (N : ℝ) ^ θ i)]
  have hp := prod_le_prod₀ (s := univ) (fun i _ => by positivity :
    ∀ i ∈ (univ : Finset (Fin (d + 2))), 0 ≤ δ / 2 * (N : ℝ) ^ θ i) (fun i _ => hf i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos (by positivity), hθ.2, Real.rpow_one, ← Nat.cast_prod] at hp
  have hc := Nat.cast_le (α := ℝ) |>.mpr (rect_lower fun i => ⌊δ * (N : ℝ) ^ θ i⌋₊)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  unfold vectors
  linarith only [hp, hc]

def shell (θ : Fin (d + 2) → ℝ) (δ : ℝ) (B j : ℕ) :=
  vectors θ δ (B ^ (j + 1)) \ vectors θ δ (B ^ j)

lemma shell_mem (hδ : 0 < δ) {B j : ℕ} {v : Fin (d + 2) → ℕ}
    (hv : v ∈ shell θ δ B j) :
    primitive v ∧ ∀ i, |(coeff v i : ℝ)| ≤ δ * ((B ^ (j + 1) : ℕ) : ℝ) ^ θ i := by
  obtain ⟨hb, hp⟩ := mem_filter.mp (mem_sdiff.mp hv).1
  refine ⟨hp, fun i => ?_⟩
  simp only [coeff, Int.cast_natCast, Nat.abs_cast]
  exact (Nat.cast_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hb i)).2).trans
    (Nat.floor_le (by positivity))

lemma shell_unique (hθ : Scaling θ) (hδ : 0 < δ) {B : ℕ} (hB : 1 < B)
    {v : Fin (d + 2) → ℕ} {j k : ℕ} (hj : v ∈ shell θ δ B j) (hk : v ∈ shell θ δ B k) :
    j = k := by
  have h (a b : ℕ) (ha : v ∈ shell θ δ B a) (hb : v ∈ shell θ δ B b) : ¬ a < b := by
    intro hab
    exact (mem_sdiff.mp hb).2 (vectors_mono hθ hδ (Nat.pow_le_pow_right
      (by omega : 0 < B) hab) (mem_sdiff.mp ha).1)
  exact le_antisymm (not_lt.mp (h k j hk hj)) (not_lt.mp (h j k hj hk))

lemma scale_tendsto {B : ℕ} (hB : 1 < B) :
    Tendsto (fun j : ℕ => B ^ (j + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hB).comp (tendsto_add_atTop_nat 1)

lemma shell_lower (hθ : Scaling θ) (hδ : 0 < δ) :
    ∃ B : ℕ, 1 < B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ j : ℕ in atTop, c * (B ^ (j + 1) : ℕ) ≤ ((shell θ δ B j).card : ℝ) := by
  let c := (δ / 2) ^ (d + 2) / 8
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (δ ^ (d + 2) / c))
  have hb : 1 < B := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hB)
  have hr : δ ^ (d + 2) ≤ B * c := ((div_lt_iff₀ hc).mp
    (lt_of_le_of_lt (le_max_right _ _) hB)).le
  refine ⟨B, hb, c, hc, ?_⟩
  filter_upwards [(scale_tendsto hb).eventually (vectors_lower hθ hδ)] with j hj
  have hprev := vectors_upper hθ hδ (pow_pos (by omega : 0 < B) j)
  have hsmall : ((vectors θ δ (B ^ j)).card : ℝ) ≤ c * (B ^ (j + 1) : ℕ) := by
    refine hprev.trans ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans ?_)
    rw [pow_succ, Nat.cast_mul]
    exact le_of_eq (by ring)
  have hadd : ((vectors θ δ (B ^ (j + 1))).card : ℝ) ≤
      ((shell θ δ B j).card : ℝ) + (vectors θ δ (B ^ j)).card := by
    unfold shell
    exact_mod_cast card_le_card_sdiff_add_card
  change (δ / 2) ^ (d + 2) / 4 * (B ^ (j + 1) : ℕ) ≤
    ((vectors θ δ (B ^ (j + 1))).card : ℝ) at hj
  unfold c at hsmall ⊢
  linarith only [hadd, hj, hsmall]

end
end PPC.Dense
