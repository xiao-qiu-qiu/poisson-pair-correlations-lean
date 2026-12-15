import PCInc
import PCSteinDefs
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Second and fourth multiplicative moments of absolute differences. -/

open Finset
namespace PPC.Stein

private abbrev Pair := ℕ × ℕ

private def diff (a : ℕ → ℤ) (p : Pair) := a p.1 - a p.2

private lemma sum_swap (N : ℕ) (f : Pair → ℝ) :
    (∑ p ∈ pairs N, f p.swap) = ∑ p ∈ pairs N, f p := by
  have hm (p : Pair) (hp : p ∈ pairs N) : p.swap ∈ pairs N := by
    obtain ⟨hb, hne⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂, h₁⟩, Ne.symm hne⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hm hm
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Swapping the two indices absorbs the second sign of an absolute difference. -/
theorem R2_bound (a : ℕ → ℤ) (N : ℕ) :
    R2 (pairs N) (fun p => (a p.1 - a p.2).natAbs) ≤ 2 * energy a N := by
  let hit := fun p q => if diff a p = diff a q then (1 : ℝ) else 0
  have hn (p q : Pair) : 0 ≤ hit p q := by unfold hit; split <;> norm_num
  have hsub := filter_subset (fun p : Pair => p.1 ≠ p.2) (Icc 1 N ×ˢ Icc 1 N)
  have hb : (∑ p ∈ pairs N, ∑ q ∈ pairs N, hit p q) ≤ energy a N := by
    refine le_trans (sum_le_sum fun p (_ : p ∈ pairs N) =>
      sum_le_sum_of_subset_of_nonneg (f := hit p) hsub (fun q _ _ => hn p q)) ?_
    exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => sum_nonneg fun q _ => hn p q
  calc
    _ ≤ ∑ p ∈ pairs N, ∑ q ∈ pairs N, (hit p q + hit p q.swap) := by
      unfold R2
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      split
      next h =>
        rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
        · have he : hit p q = 1 := ite_eq_left h
          exact he.symm.le.trans (le_add_of_nonneg_right (hn _ _))
        · have he : diff a p = diff a q.swap := by
            simpa only [diff, Prod.fst_swap, Prod.snd_swap, neg_sub] using h
          have hm : hit p q.swap = 1 := ite_eq_left he
          exact hm.symm.le.trans (le_add_of_nonneg_left (hn _ _))
      next => exact add_nonneg (hn _ _) (hn _ _)
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_swap N (hit _), two_mul]
      exact add_le_add hb hb

private def quotient (v : Pair → ℕ) (x : Pair × Pair) : ℚ :=
  (v x.1 : ℚ) / v x.2

private def freq (s : Finset Pair) (v : Pair → ℕ) (r : ℚ) : ℕ :=
  ((s ×ˢ s).filter fun x => quotient v x = r).card

private lemma quotient_eq (a : ℕ → ℤ) (p q : Pair) :
    quotient (fun p => (a p.1 - a p.2).natAbs) (p, q) =
      |Incidence.ratio (fun i => (a i : ℚ)) p q| := by
  simp only [quotient, Incidence.ratio, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_div]

private lemma freq_bound {a : ℕ → ℤ} (ha : Function.Injective a) (N : ℕ) (t : Finset ℚ) :
    (∑ r ∈ t, freq (pairs N) (fun p => (a p.1 - a p.2).natAbs) r) ^ 2 ≤
      (576 * N ^ 6) * t.card := by
  rcases t.eq_empty_or_nonempty with he | ht
  · simp [he]
  let X := t.card.sqrt + 1
  have hx : X ^ 2 ≤ 4 * t.card := by
    have hs := Nat.sqrt_pos.mpr (card_pos.mpr ht)
    calc
      _ ≤ (2 * t.card.sqrt) ^ 2 := Nat.pow_le_pow_left (by unfold X; omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  let S := t ∪ t.image (fun r => -r)
  have hS : ∀ r : ℚ, |r| ∈ t → r ∈ S := by
    intro r hr
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr
      exact mem_union_left _ hr
    · rw [abs_of_nonpos h] at hr
      exact mem_union_right _ (mem_image.mpr ⟨-r, hr, neg_neg r⟩)
  have hcard : S.card ≤ 3 * X ^ 2 := by
    have hl : t.card < X ^ 2 := Nat.lt_succ_sqrt' _
    exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans (by omega))
  have hq : Function.Injective (fun i => (a i : ℚ)) :=
    fun _ _ h => ha (Int.cast_injective h)
  have hi := Incidence.ratio_bound hq N X (Nat.succ_pos _) (fun r => |r| ∈ t) S hS hcard
  have hc : (∑ r ∈ t, freq (pairs N) (fun p => (a p.1 - a p.2).natAbs) r) ≤
      12 * N ^ 3 * X := by
    unfold freq
    rw [sum_card_fiberwise_eq_card_filter, card_eq_sum_ones, sum_filter, sum_product]
    simp only [quotient_eq]
    exact hi
  calc
    _ ≤ (12 * N ^ 3 * X) ^ 2 := Nat.pow_le_pow_left hc _
    _ = 144 * N ^ 6 * X ^ 2 := by ring
    _ ≤ 144 * N ^ 6 * (4 * t.card) := Nat.mul_le_mul_left _ hx
    _ = _ := by ring

/-- On a set of `m` slopes the smallest multiplicity has square at most
`L / m`. Removing it gives the harmonic sum without an explicit sorting. -/
private lemma square_sum (f : ℚ → ℕ) (L : ℕ)
    (hf : ∀ t : Finset ℚ, (∑ r ∈ t, f r) ^ 2 ≤ L * t.card) (t : Finset ℚ) :
    (∑ r ∈ t, (f r : ℝ) ^ 2) ≤ L * (harmonic t.card : ℝ) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with he | ht
    · simp [he]
    obtain ⟨x, hx, hmin⟩ := exists_min_image t f ht
    have hm : t.card * f x ≤ ∑ r ∈ t, f r := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum hmin
    have hc : 0 < t.card := card_pos.mpr ht
    have hx' : f x ^ 2 * t.card ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ hc
      calc
        _ = (t.card * f x) ^ 2 := by ring
        _ ≤ L * t.card := (Nat.pow_le_pow_left hm _).trans (hf t)
        _ = _ := mul_comm _ _
    have hterm : (f x : ℝ) ^ 2 ≤ (L : ℝ) * (t.card : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast hx'
    have hh : harmonic t.card = harmonic (t.erase x).card + (t.card : ℚ)⁻¹ := by
      simpa only [card_erase_add_one hx] using harmonic_succ (t.erase x).card
    rw [← sum_erase_add _ _ hx, hh, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
    exact add_le_add (ih _ (erase_ssubset hx)) hterm

private lemma R4_eq (s : Finset Pair) (v : Pair → ℕ) (hv : ∀ p ∈ s, 0 < v p) :
    R4 s v = ∑ r ∈ (s ×ˢ s).image (quotient v), (freq s v r : ℝ) ^ 2 := by
  let X := s ×ˢ s
  let F := quotient v
  calc
    R4 s v = ∑ x ∈ X, ∑ y ∈ X, if F y = F x then (1 : ℝ) else 0 := by
      unfold R4 X
      rw [sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_comm, sum_product]
      refine sum_congr rfl fun t _ => sum_congr rfl fun q hq => ?_
      have hr' : (v r : ℚ) ≠ 0 := by exact_mod_cast (hv r hr).ne'
      have hq' : (v q : ℚ) ≠ 0 := by exact_mod_cast (hv q hq).ne'
      have he : F (t, q) = F (p, r) ↔ v p * v q = v r * v t := by
        dsimp [F, quotient]
        rw [div_eq_div_iff hq' hr', eq_comm, mul_comm (v t : ℚ)]
        norm_cast
      simp only [he]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (s := X) (t := X.image F) (g := F)
        (fun _ hx => mem_image_of_mem F hx)]
      refine sum_congr rfl fun r _ => ?_
      calc
        _ = ∑ x ∈ X with F x = r, (freq s v r : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2, sum_boole]
          rfl
        _ = _ := by rw [sum_const, nsmul_eq_mul, sq]; rfl

private lemma harmonic_card_bound (N : ℕ) (v : Pair → ℕ) :
    (harmonic (((pairs N ×ˢ pairs N).image (quotient v)).card) : ℝ) ≤
      4 * (1 + Real.log N) := by
  have hp : (pairs N).card ≤ N ^ 2 := by
    unfold pairs
    refine (card_filter_le _ _).trans ?_
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  have ht : ((pairs N ×ˢ pairs N).image (quotient v)).card ≤ N ^ 4 := by
    refine card_image_le.trans ?_
    rw [card_product, show N ^ 4 = N ^ 2 * N ^ 2 by ring]
    exact Nat.mul_le_mul hp hp
  calc
    _ ≤ (harmonic (N ^ 4) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right ht) (by intros; positivity)
    _ ≤ 1 + Real.log (↑(N ^ 4) : ℝ) := harmonic_le_one_add_log _
    _ ≤ _ := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
      linarith

/-- Fourth multiplicative moment, uniform in the magnitudes of the differences. -/
theorem R4_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ → ℤ), Function.Injective a → ∀ N : ℕ,
      R4 (pairs N) (fun p => (a p.1 - a p.2).natAbs) ≤
        K * (N : ℝ) ^ 6 * (1 + Real.log N) := by
  refine ⟨2304, by norm_num, ?_⟩
  intro a ha N
  let v := fun p : Pair => (a p.1 - a p.2).natAbs
  have hv : ∀ p ∈ pairs N, 0 < v p := fun p hp =>
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (ha.ne (mem_filter.mp hp).2))
  rw [R4_eq _ v hv]
  refine (square_sum _ _ (freq_bound ha N) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (harmonic_card_bound N v) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)

end PPC.Stein
