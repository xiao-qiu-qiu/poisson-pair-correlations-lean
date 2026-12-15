import PCDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One-coordinate incidences for joint pair correlations.

Partition the two axes by rank into blocks of length `X`. A line visits at most
`2 * (N / X) + 1` cells. Cauchy-Schwarz on each line reduces the count to
ordered pairs in the same cell, including a diagonal term for every slope.
-/

open Finset

namespace PPC
namespace Incidence

section Counting

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

private lemma sum_on_fibers (s : Finset α) (f : α → β) (w : α → α → ℕ) :
    (∑ x ∈ s, ∑ y ∈ s, if f y = f x then w x y else 0) =
      ∑ b ∈ s.image f, ∑ x ∈ s with f x = b, ∑ y ∈ s with f y = b, w x y := by
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun _ hx => mem_image_of_mem f hx)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2, sum_filter]

private lemma sum_pairs_one (s : Finset α) :
    (∑ _ ∈ s, ∑ _ ∈ s, (1 : ℕ)) = s.card ^ 2 := by
  simp [sq]

private lemma cell_cauchy (s : Finset α) (cell : α → γ) (B : ℕ)
    (h : (s.image cell).card ≤ B) :
    s.card ^ 2 ≤ B * ∑ x ∈ s, ∑ y ∈ s, if cell y = cell x then (1 : ℕ) else 0 := by
  rw [sum_on_fibers s cell (fun _ _ => 1)]
  simp only [sum_pairs_one]
  have cs := sum_mul_sq_le_sq_mul_sq (s.image cell) (fun _ => (1 : ℕ))
    (fun c => (s.filter fun x => cell x = c).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one,
    ← card_eq_sum_card_image cell s] at cs
  exact cs.trans (Nat.mul_le_mul_right _ h)

private lemma line_cauchy (s : Finset α) (f : α → β) (cell : α → γ) (B : ℕ)
    (h : ∀ b, ((s.filter fun x => f x = b).image cell).card ≤ B) :
    (∑ x ∈ s, ∑ y ∈ s, if f y = f x then (1 : ℕ) else 0) ≤
      B * ∑ x ∈ s, ∑ y ∈ s,
        if f y = f x then (if cell y = cell x then (1 : ℕ) else 0) else 0 := by
  rw [sum_on_fibers s f (fun _ _ => 1),
    sum_on_fibers s f (fun x y => if cell y = cell x then 1 else 0), mul_sum]
  simp only [sum_pairs_one]
  exact sum_le_sum fun b _ => cell_cauchy _ cell B (h b)

variable {ι : Type*} [DecidableEq α]

/-- A distinct pair determines at most one slope. A repeated point contributes
once for each slope, and each cell contains at most `L` points. -/
private lemma local_pairs (s : Finset α) (S : Finset ι) (f : ι → α → β)
    (cell : α → γ) (L : ℕ)
    (hcell : ∀ x ∈ s, (s.filter fun y => cell y = cell x).card ≤ L)
    (huniq : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ m n, f m y = f m x → f n y = f n x → m = n) :
    (∑ m ∈ S, ∑ x ∈ s, ∑ y ∈ s,
      if f m y = f m x then (if cell y = cell x then (1 : ℕ) else 0) else 0) ≤
        s.card * (S.card + L) := by
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ s, ((if y = x then S.card else 0) +
        (if cell y = cell x then (1 : ℕ) else 0)) := by
      refine sum_le_sum fun y hy => ?_
      by_cases he : y = x
      · subst y
        simp
      by_cases hc : cell y = cell x
      · simp only [hc, ite_true, ite_eq_right he, zero_add, sum_boole, Nat.cast_id]
        exact card_le_one.mpr fun m hm n hn =>
          huniq x hx y hy he m n (mem_filter.mp hm).2 (mem_filter.mp hn).2
      · simp [he, hc]
    _ ≤ S.card + L := by
      rw [sum_add_distrib, sum_boole]
      simpa [hx] using Nat.add_le_add_left (hcell x hx) S.card

end Counting

private abbrev Point := ℕ × ℕ

private def rank (s : Finset ℕ) (a : ℕ → ℚ) (i : ℕ) : ℕ :=
  (s.filter fun j => a j < a i).card

private def cell (s : Finset ℕ) (a : ℕ → ℚ) (X : ℕ) (p : Point) : Point :=
  (rank s a p.1 / X, rank s a p.2 / X)

private def intercept (a : ℕ → ℚ) (m : ℚ) (p : Point) : ℚ :=
  a p.1 - m * a p.2

variable {s : Finset ℕ} {a : ℕ → ℚ} {X : ℕ}

private lemma rank_mono {i j : ℕ} (h : a i ≤ a j) :
    rank s a i ≤ rank s a j :=
  card_le_card (monotone_filter_right s fun _ _ hi => lt_of_lt_of_le hi h)

private lemma rank_strict {i j : ℕ} (hi : i ∈ s) (h : a i < a j) :
    rank s a i < rank s a j := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (monotone_filter_right s fun _ _ hk => lt_trans hk h)).mpr ?_
  exact ⟨i, mem_filter.mpr ⟨hi, h⟩, by simp⟩

private lemma recover_index (ha : Function.Injective a) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hb : rank s a i / X = rank s a j / X)
    (hr : rank s a i % X = rank s a j % X) : i = j := by
  have he : rank s a i = rank s a j := by
    calc
      _ = X * (rank s a i / X) + rank s a i % X := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [hb, hr, Nat.div_add_mod]
  apply ha
  exact le_antisymm (le_of_not_gt fun h => (rank_strict hj h).ne he.symm)
    (le_of_not_gt fun h => (rank_strict hi h).ne he)

private lemma cell_size (ha : Function.Injective a) (hX : 1 ≤ X) (p : Point) :
    ((s ×ˢ s).filter fun q => cell s a X q = cell s a X p).card ≤ X ^ 2 := by
  let rem := fun q : Point => (rank s a q.1 % X, rank s a q.2 % X)
  have hc : (range X ×ˢ range X).card = X ^ 2 := by simp [sq]
  rw [← hc]
  apply card_le_card_of_injOn rem
  · intro q _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hX), mem_range.mpr (Nat.mod_lt _ hX)⟩
  intro q hq r hr he
  obtain ⟨hq, hqc⟩ := mem_filter.mp hq
  obtain ⟨hr, hrc⟩ := mem_filter.mp hr
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  obtain ⟨hr₁, hr₂⟩ := mem_product.mp hr
  have hcqr := hqc.trans hrc.symm
  exact Prod.ext
    (recover_index ha hq₁ hr₁ (congrArg Prod.fst hcqr) (congrArg Prod.fst he))
    (recover_index ha hq₂ hr₂ (congrArg Prod.snd hcqr) (congrArg Prod.snd he))

private lemma rank_div_le (i : ℕ) : rank s a i / X ≤ s.card / X :=
  Nat.div_le_div_right (card_filter_le _ _)

/-- Orient the first axis according to the slope. Along the line the two
oriented block indices are monotone, so their sum distinguishes the cells. -/
private lemma line_cells (m b : ℚ) :
    (((s ×ˢ s).filter fun p => intercept a m p = b).image (cell s a X)).card ≤
      2 * (s.card / X) + 1 := by
  let code := fun c : Point =>
    if 0 ≤ m then c.2 + c.1 else c.2 + (s.card / X - c.1)
  have unique (p q : Point) (hp : intercept a m p = b) (hq : intercept a m q = b)
      (hle : a p.2 ≤ a q.2) (he : code (cell s a X p) = code (cell s a X q)) :
      cell s a X p = cell s a X q := by
    have h₂ : rank s a p.2 / X ≤ rank s a q.2 / X :=
      Nat.div_le_div_right (rank_mono hle)
    unfold intercept at hp hq
    by_cases hm : 0 ≤ m
    · have h₁ : rank s a p.1 / X ≤ rank s a q.1 / X :=
        Nat.div_le_div_right (rank_mono (by linarith only [hp, hq, mul_le_mul_of_nonneg_left hle hm]))
      simp only [code, hm, ite_true, cell] at he
      exact Prod.ext (by dsimp [cell]; omega) (by dsimp [cell]; omega)
    · have h₁ : rank s a q.1 / X ≤ rank s a p.1 / X :=
        Nat.div_le_div_right (rank_mono (by
          linarith only [hp, hq, mul_le_mul_of_nonpos_left hle (le_of_not_ge hm)]))
      have hcap : rank s a p.1 / X ≤ s.card / X := rank_div_le _
      simp only [code, ite_eq_right hm, cell] at he
      exact Prod.ext (by dsimp [cell]; omega) (by dsimp [cell]; omega)
  refine le_trans (card_le_card_of_injOn (t := range (2 * (s.card / X) + 1)) code ?_ ?_)
    (card_range _).le
  · intro c hc
    obtain ⟨p, _, rfl⟩ := mem_image.mp hc
    have h₁ : rank s a p.1 / X ≤ s.card / X := rank_div_le _
    have h₂ : rank s a p.2 / X ≤ s.card / X := rank_div_le _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [two_mul]
    dsimp [code, cell]
    split
    · exact Nat.add_le_add h₂ h₁
    · exact Nat.add_le_add h₂ (Nat.sub_le _ _)
  intro c hc d hd he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  rcases le_total (a p.2) (a q.2) with h | h
  · exact unique p q hp' hq' h he
  · exact (unique q p hq' hp' h he.symm).symm

private lemma slope_unique (ha : Function.Injective a) (p q : Point) (hne : q ≠ p)
    (m n : ℚ) (hm : intercept a m q = intercept a m p)
    (hn : intercept a n q = intercept a n p) : m = n := by
  unfold intercept at hm hn
  have h₂ : a q.2 - a p.2 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hm
    exact hne (Prod.ext (ha (by linarith only [hm])) (ha he))
  apply mul_right_cancel₀ h₂
  rw [mul_sub, mul_sub]
  linarith only [hm, hn]

private lemma grid_bound (ha : Function.Injective a) (hX : 1 ≤ X) (S : Finset ℚ) :
    (∑ m ∈ S, ∑ p ∈ s ×ˢ s, ∑ q ∈ s ×ˢ s,
      if intercept a m q = intercept a m p then (1 : ℕ) else 0) ≤
      (2 * (s.card / X) + 1) * (s.card ^ 2 * (S.card + X ^ 2)) := by
  have hlocal := local_pairs (s ×ˢ s) S (intercept a) (cell s a X) (X ^ 2)
    (fun p _ => cell_size ha hX p) (fun p _ q _ => slope_unique ha p q)
  rw [card_product, ← sq] at hlocal
  refine le_trans ?_ (Nat.mul_le_mul_left _ hlocal)
  rw [mul_sum]
  exact sum_le_sum fun m _ =>
    line_cauchy _ (intercept a m) (cell s a X) _ (line_cells m)

private def slopes (X : ℕ) : Finset ℚ :=
  (Icc (-(X : ℤ)) (X : ℤ) ×ˢ Icc 1 X).image fun t => (t.1 : ℚ) / (t.2 : ℚ)

private lemma mem_slopes {r : ℚ} (h : height r ≤ X) : r ∈ slopes X := by
  obtain ⟨hnum, hden⟩ := max_le_iff.mp h
  refine mem_image.mpr ⟨(r.num, r.den), mem_product.mpr ⟨?_, ?_⟩, Rat.num_div_den r⟩
  · exact mem_Icc.mpr (by dsimp; omega)
  · exact mem_Icc.mpr ⟨r.den_pos, hden⟩

private lemma slopes_card (hX : 1 ≤ X) : (slopes X).card ≤ 3 * X ^ 2 := by
  unfold slopes
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, sq, ← mul_assoc]
  exact Nat.mul_le_mul_right X (by omega)

def ratio (a : ℕ → ℚ) (p q : ℕ × ℕ) : ℚ :=
  (a p.1 - a p.2) / (a q.1 - a q.2)

private def transposePair (t : Point × Point) : Point × Point :=
  ((t.1.1, t.2.1), (t.1.2, t.2.2))

private lemma ratio_le_grid (ha : Function.Injective a) (N : ℕ)
    (P : ℚ → Prop) [DecidablePred P] (S : Finset ℚ) (hS : ∀ r, P r → r ∈ S) :
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, if P (ratio a p q) then (1 : ℕ) else 0) ≤
      ∑ m ∈ S, ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ∑ q ∈ Icc 1 N ×ˢ Icc 1 N,
        if intercept a m q = intercept a m p then (1 : ℕ) else 0 := by
  let grid := Icc 1 N ×ˢ Icc 1 N
  let hit := fun (m : ℚ) (u : Point × Point) =>
    if intercept a m u.2 = intercept a m u.1 then (1 : ℕ) else 0
  calc
    _ = ∑ t ∈ pairs N ×ˢ pairs N,
        if P (ratio a t.1 t.2) then (1 : ℕ) else 0 := by rw [sum_product]
    _ ≤ ∑ u ∈ grid ×ˢ grid, ∑ m ∈ S, hit m u := by
      apply sum_le_sum_of_injOn transposePair
      · exact (Function.LeftInverse.injective (g := transposePair)
          (f := transposePair) (fun _ => rfl)).injOn
      · intro u hu
        obtain ⟨⟨p, q⟩, ht, rfl⟩ := mem_image.mp hu
        obtain ⟨hp, hq⟩ := mem_product.mp ht
        obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
        obtain ⟨hq₁, hq₂⟩ := mem_product.mp (mem_filter.mp hq).1
        exact mem_product.mpr ⟨mem_product.mpr ⟨hp₁, hq₁⟩, mem_product.mpr ⟨hp₂, hq₂⟩⟩
      · rintro ⟨p, q⟩ ht
        split
        next h =>
          have hn : a q.1 - a q.2 ≠ 0 :=
            sub_ne_zero.mpr (ha.ne (mem_filter.mp (mem_product.mp ht).2).2)
          have he : intercept a (ratio a p q) (p.2, q.2) =
              intercept a (ratio a p q) (p.1, q.1) := by
            have hm : ratio a p q * (a q.1 - a q.2) = a p.1 - a p.2 :=
              div_mul_cancel₀ _ hn
            rw [mul_sub] at hm
            dsimp [intercept]
            linarith only [hm]
          refine le_trans ?_ (single_le_sum (f := fun m => hit m (transposePair (p, q)))
            (fun _ _ => Nat.zero_le _) (hS _ h))
          simp [hit, transposePair, he]
        next => exact Nat.zero_le _
      · exact fun _ _ _ => Nat.zero_le _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_product grid grid (hit m)

/-- The rank-block estimate for any test supported on at most `3 * X²` slopes. -/
theorem ratio_bound (ha : Function.Injective a) (N X : ℕ) (hX : 1 ≤ X)
    (P : ℚ → Prop) [DecidablePred P] (S : Finset ℚ) (hS : ∀ r, P r → r ∈ S)
    (hcard : S.card ≤ 3 * X ^ 2) :
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, if P (ratio a p q) then (1 : ℕ) else 0) ≤
      12 * N ^ 3 * X := by
  by_cases h : X ≤ N
  · have hg := (ratio_le_grid ha N P S hS).trans
      (grid_bound (s := Icc 1 N) ha hX S)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hg
    have hc : (2 * (N / X) + 1) * X ≤ 3 * N := by
      rw [add_mul, one_mul, mul_assoc]
      have := Nat.div_mul_le_self N X
      omega
    calc
      _ ≤ _ := hg
      _ ≤ (2 * (N / X) + 1) * (N ^ 2 * (3 * X ^ 2 + X ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard _))
      _ = (2 * (N / X) + 1) * X * (4 * N ^ 2 * X) := by ring
      _ ≤ 3 * N * (4 * N ^ 2 * X) := Nat.mul_le_mul_right _ hc
      _ = 12 * N ^ 3 * X := by ring
  · have hp : (pairs N).card ≤ N ^ 2 := by
      unfold pairs
      refine (card_filter_le _ _).trans ?_
      rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
    calc
      _ ≤ ∑ _ ∈ pairs N, ∑ _ ∈ pairs N, (1 : ℕ) := by
        exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
      _ = (pairs N).card ^ 2 := sum_pairs_one _
      _ ≤ (N ^ 2) ^ 2 := Nat.pow_le_pow_left hp _
      _ = N ^ 3 * N := by ring
      _ ≤ N ^ 3 * X := Nat.mul_le_mul_left _ (le_of_not_ge h)
      _ ≤ 12 * N ^ 3 * X := by rw [mul_assoc]; omega

end Incidence

open Incidence in
/-- The one-coordinate bound for signed quotients of ordered differences. -/
theorem incidence_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ → ℤ), Function.Injective a →
      ∀ (N X : ℕ), 1 ≤ N → 1 ≤ X →
        (∑ p ∈ pairs N, ∑ q ∈ pairs N,
          if height (((a p.1 - a p.2 : ℤ) : ℚ) / ((a q.1 - a q.2 : ℤ) : ℚ)) ≤ X
          then (1 : ℝ) else 0) ≤ K * (N : ℝ) ^ 3 * (X : ℝ) := by
  refine ⟨12, by norm_num, ?_⟩
  intro a ha N X _ hX
  have hq : Function.Injective (fun i => (a i : ℚ)) := by
    intro i j h
    exact ha (Int.cast_injective h)
  have h := ratio_bound hq N X hX (fun r => height r ≤ X) (slopes X)
    (fun _ => mem_slopes) (slopes_card hX)
  simp only [sum_boole, Nat.cast_id] at h
  simpa only [sum_boole, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, Int.cast_sub, ratio] using! (Nat.cast_le (α := ℝ)).mpr h

end PPC
