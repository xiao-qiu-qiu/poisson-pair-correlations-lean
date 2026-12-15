import PCDetDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite overlap count for two near-diagonal strips. With `T³ = R`, discard
the two large-gcd events and the band `D < T² R'`. The remaining weights
are at most `33 / T`.
-/

open Finset
namespace PPC
noncomputable section
namespace Det

variable {T : ℝ} {R R' : ℕ}

private lemma square_tail (hT : 0 < T) (U : ℕ) :
    (∑ d ∈ Ico ⌈T⌉₊ U, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 / T := by
  by_cases hu : ⌈T⌉₊ ≤ U
  · let f := fun d : ℕ => -(2 : ℝ) / d
    calc
      _ ≤ ∑ d ∈ Ico ⌈T⌉₊ U, (f (d + 1) - f d) := by
        refine sum_le_sum fun d hd => ?_
        have hd' : 1 ≤ d := (Nat.ceil_pos.mpr hT).trans_le (mem_Ico.mp hd).1
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd'
        have hd₀ : (0 : ℝ) < d := zero_lt_one.trans_le hd₁
        dsimp [f]
        push_cast
        field_simp
        nlinarith only [hd₁]
      _ = f U - f ⌈T⌉₊ := sum_Ico_sub f hu
      _ ≤ 2 / T := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hT (Nat.le_ceil T)
        dsimp [f]
        rw [neg_div, neg_div]
        linarith only [h, show (0 : ℝ) ≤ 2 / U by positivity]
  · rw [Ico_eq_empty_of_le (le_of_not_ge hu), sum_empty]
    positivity

private def large (T : ℝ) (i j : ℕ) : ℝ :=
  if T < (Nat.gcd i j : ℝ) then 1 else 0

private lemma gcd_tail (hT : 0 < T) (hR : 1 ≤ R) (hR' : 1 ≤ R') :
    (∑ i ∈ Icc R (16 * R), ∑ j ∈ Icc R' (16 * R'), large T i j) ≤
      (16 * (R : ℝ)) * (16 * (R' : ℝ)) * (2 / T) := by
  let U := 16 * R
  let V := 16 * R'
  let g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2
  let bad := (Icc R U ×ˢ Icc R' V).filter fun p => T < (g p : ℝ)
  have hm : ∀ p ∈ bad, g p ∈ Ico ⌈T⌉₊ (U + 1) := by
    intro p hp
    obtain ⟨hbox, hg⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_product.mp hbox).1
    have hd : g p ≤ p.1 := Nat.le_of_dvd (hR.trans hl) (Nat.gcd_dvd_left _ _)
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr hg.le, Nat.lt_succ_of_le (hd.trans hu)⟩
  rw [← sum_product' _ _ (large T)]
  unfold large
  rw [sum_boole]
  change (bad.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_tail hT (U + 1))
    (by positivity : 0 ≤ (16 * (R : ℝ)) * (16 * (R' : ℝ))))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : 0 < d := (Nat.ceil_pos.mpr hT).trans_le (mem_Ico.mp hd).1
  have hsub : (bad.filter fun p => g p = d) ⊆
      ((range U.succ).filter fun i => i ≠ 0 ∧ d ∣ i) ×ˢ
      ((range V.succ).filter fun j => j ≠ 0 ∧ d ∣ j) := by
    intro p hp
    obtain ⟨hb, rfl⟩ := mem_filter.mp hp
    obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hb).1
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi₂),
        Nat.ne_of_gt (hR.trans hi₁), Nat.gcd_dvd_left _ _⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj₂),
        Nat.ne_of_gt (hR'.trans hj₁), Nat.gcd_dvd_right _ _⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product, Nat.card_multiples', Nat.card_multiples', ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)]
  have h := Nat.mul_le_mul (Nat.div_mul_le_self U d) (Nat.div_mul_le_self V d)
  rw [mul_mul_mul_comm, ← sq] at h
  dsimp [U, V] at h ⊢
  exact_mod_cast h

private lemma den_mul_gcd (k k' : ℕ) (hk' : 0 < k') :
    ((k : ℚ) / k').den * Nat.gcd k k' = k' := by
  have he : (k : ℚ) / k' = Rat.divInt (k : ℤ) (k' : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [he, Rat.den_divInt, ite_eq_right (by exact_mod_cast hk'.ne'), Int.gcd_eq_natAbs,
    Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm k' k]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

private def band (T : ℝ) (R' h k h' k' : ℕ) : ℝ :=
  if (detAbs (h, k) (h', k') : ℝ) < T ^ 2 * R' then 1 else 0

private lemma band_count (hT : 0 < T) (hTR : T ≤ R') {h : ℕ} (hh : T ^ 3 ≤ h)
    (k h' : ℕ) :
    (∑ k' ∈ Icc R' (16 * R'), band T R' h k h' k') ≤ 3 * (R' : ℝ) / T := by
  let s := (Icc R' (16 * R')).filter fun j =>
    (detAbs (h, k) (h', j) : ℝ) < T ^ 2 * R'
  unfold band
  rw [sum_boole]
  change (s.card : ℝ) ≤ _
  rcases s.eq_empty_or_nonempty with he | hs
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have hc : (s.card : ℝ) ≤ (b : ℝ) + 1 - a := by
    have hsub : s ⊆ Icc a b :=
      fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
    have hu := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
    rwa [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hu
  have he (j : ℕ) (hj : j ∈ s) :
      |(h' : ℝ) * k - h * (j : ℝ)| < T ^ 2 * R' := by
    simpa only [detAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      using (mem_filter.mp hj).2
  have hw : T * ((b : ℝ) - a) ≤ 2 * R' := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hT)).mp
    have hlo := (abs_lt.mp (he b hb)).1
    have hhi := (abs_lt.mp (he a ha)).2
    have hwidth := mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr (Nat.cast_le.mpr hab : (a : ℝ) ≤ b))
    linarith only [hlo, hhi, hwidth]
  rw [le_div_iff₀ hT]
  linarith only [mul_le_mul_of_nonneg_left hc hT.le, hw, hTR]

private lemma height_gain (hT : 0 < T) {k k' : ℕ} (hk' : T ^ 2 ≤ k')
    (hg : (Nat.gcd k k' : ℝ) ≤ T) :
    (height ((k : ℚ) / k') : ℝ)⁻¹ ≤ 1 / T := by
  have hk₀ : 0 < k' := Nat.cast_pos (α := ℝ) |>.mp ((sq_pos_of_pos hT).trans_le hk')
  have hg₀ : (0 : ℝ) < Nat.gcd k k' := by
    exact_mod_cast Nat.gcd_pos_of_pos_right k hk₀
  have hd : T ≤ (((k : ℚ) / k').den : ℝ) := by
    apply (mul_le_mul_iff_left₀ hg₀).mp
    rw [← Nat.cast_mul, den_mul_gcd _ _ hk₀]
    exact (mul_le_mul_of_nonneg_left hg hT.le).trans (by rwa [← sq])
  have hh : T ≤ (height ((k : ℚ) / k') : ℝ) :=
    hd.trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [one_div]
  exact (inv_le_inv₀ (hT.trans_le hh) hT).mpr hh

private lemma good_weight (hT : 0 < T) (hR' : (0 : ℝ) < R')
    {h k h' k' : ℕ} (hk : (k : ℝ) + k' ≤ 32 * R') (hk' : T ^ 2 ≤ k')
    (gh : (Nat.gcd h h' : ℝ) ≤ T) (gk : (Nat.gcd k k' : ℝ) ≤ T)
    (hd : T ^ 2 * R' ≤ (detAbs (h, k) (h', k') : ℝ)) :
    detWeight (h, k) (h', k') ≤ 33 / T := by
  have hd₀ : (0 : ℝ) < detAbs (h, k) (h', k') :=
    (mul_pos (sq_pos_of_pos hT) hR').trans_le hd
  have hne : detAbs (h, k) (h', k') ≠ 0 := by exact_mod_cast hd₀.ne'
  have hfrac : ((k : ℝ) + k') * Nat.gcd h h' / (detAbs (h, k) (h', k') : ℝ) ≤
      32 / T := by
    rw [div_le_div_iff₀ hd₀ hT]
    calc
      _ ≤ 32 * R' * T * T := mul_le_mul_of_nonneg_right
        (mul_le_mul hk gh (by positivity) (by positivity)) hT.le
      _ = 32 * (T ^ 2 * R') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  rw [detWeight, ite_eq_right hne]
  refine (min_le_right _ _).trans ((add_le_add (height_gain hT hk' gk) hfrac).trans ?_)
  rw [← add_div]
  norm_num

private lemma weight_majorant (hT : 0 < T) (hR' : (0 : ℝ) < R')
    {h k h' k' : ℕ} (hk : (k : ℝ) + k' ≤ 32 * R') (hk' : T ^ 2 ≤ k') :
    detWeight (h, k) (h', k') ≤
      33 / T + large T h h' + large T k k' + band T R' h k h' k' := by
  have hw := detWeight_le_one (h, k) (h', k')
  have ht : 0 ≤ 33 / T := by positivity
  have hh : 0 ≤ large T h h' := by unfold large; split <;> norm_num
  have hb : 0 ≤ band T R' h k h' k' := by unfold band; split <;> norm_num
  by_cases gk : T < (Nat.gcd k k' : ℝ)
  · rw [show large T k k' = 1 from ite_eq_left gk]
    linarith only [hw, ht, hh, hb]
  rw [show large T k k' = 0 from ite_eq_right gk, add_zero]
  by_cases gh : T < (Nat.gcd h h' : ℝ)
  · rw [show large T h h' = 1 from ite_eq_left gh]
    linarith only [hw, ht, hb]
  rw [show large T h h' = 0 from ite_eq_right gh, add_zero]
  unfold band
  split
  next => linarith only [hw, ht]
  next hd =>
    rw [add_zero]
    exact good_weight hT hR' hk hk' (le_of_not_gt gh) (le_of_not_gt gk) (le_of_not_gt hd)

private lemma box_bound (hR : 1 ≤ R) (hRR' : R ≤ R') (hT : 1 ≤ T)
    (hcube : T ^ 3 = R) :
    (∑ p ∈ Icc R (16 * R) ×ˢ Icc R (16 * R),
      ∑ q ∈ Icc R' (16 * R') ×ˢ Icc R' (16 * R'), detWeight p q) ≤
        (38 * 16 ^ 4) * (R : ℝ) ^ 2 * (R' : ℝ) ^ 2 / T := by
  let I := Icc R (16 * R)
  let J := Icc R' (16 * R')
  have ht := zero_lt_one.trans_le hT
  have hr' := hR.trans hRR'
  have hr₀ : (0 : ℝ) < R' := by exact_mod_cast (show 0 < R' from hr')
  have ht₂ : T ^ 2 ≤ R' := calc
    _ ≤ T ^ 3 := pow_le_pow_right₀ hT (by decide)
    _ ≤ _ := hcube.trans_le (Nat.cast_le.mpr hRR')
  have htr : T ≤ R' := (le_self_pow₀ hT (by decide : 2 ≠ 0)).trans ht₂
  have hi : (I.card : ℝ) ≤ 16 * R := by
    exact_mod_cast (show I.card ≤ 16 * R by unfold I; rw [Nat.card_Icc]; omega)
  have hj : (J.card : ℝ) ≤ 16 * R' := by
    exact_mod_cast (show J.card ≤ 16 * R' by unfold J; rw [Nat.card_Icc]; omega)
  have hg := gcd_tail ht hR hr'
  have hband : (∑ h ∈ I, ∑ k ∈ I, ∑ h' ∈ J, ∑ k' ∈ J, band T R' h k h' k') ≤
      (I.card : ℝ) * (I.card * (J.card * (16 * (R' : ℝ) / T))) := by
    simp only [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun h hh => sum_le_sum fun k _ => sum_le_sum fun h' _ => ?_
    have hh' := hcube.trans_le (Nat.cast_le.mpr (mem_Icc.mp hh).1)
    exact (band_count ht htr hh' k h').trans (by gcongr; norm_num)
  simp only [sum_product]
  calc
    _ ≤ ∑ h ∈ I, ∑ k ∈ I, ∑ h' ∈ J, ∑ k' ∈ J,
        (33 / T + large T h h' + large T k k' + band T R' h k h' k') := by
      refine sum_le_sum fun h _ => sum_le_sum fun k hk =>
        sum_le_sum fun h' _ => sum_le_sum fun k' hk' => ?_
      have hu : (k : ℝ) + k' ≤ 32 * R' := by
        have hk₁ := (mem_Icc.mp hk).2
        have hk₂ := (mem_Icc.mp hk').2
        exact_mod_cast (by omega : k + k' ≤ 32 * R')
      exact weight_majorant ht hr₀ hu (ht₂.trans (Nat.cast_le.mpr (mem_Icc.mp hk').1))
    _ ≤ (16 * (R : ℝ)) * (16 * R * (16 * R' * (16 * R' * (33 / T)))) +
        16 * R * (16 * R' * (16 * R * (16 * R') * (2 / T))) +
        16 * R * (16 * R' * (16 * R * (16 * R') * (2 / T))) +
        16 * R * (16 * R * (16 * R' * (16 * R' / T))) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have hn : 0 ≤ ∑ i ∈ I, ∑ j ∈ J, large T i j := by
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold large; split <;> norm_num
      refine add_le_add ?_ (hband.trans ?_)
      · gcongr
      · gcongr
    _ = _ := by ring

end Det

/-- Uniform power saving for arbitrary subfamilies in the two boxes, even if
every parallel pair is counted with weight one. -/
theorem det_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {R R' : ℕ} {s t : Finset (ℕ × ℕ)},
      1 ≤ R → R ≤ R' →
      s ⊆ Icc R (16 * R) ×ˢ Icc R (16 * R) →
      t ⊆ Icc R' (16 * R') ×ˢ Icc R' (16 * R') →
      (∑ p ∈ s, ∑ q ∈ t, detWeight p q) ≤
        K * (R : ℝ) ^ 2 * (R' : ℝ) ^ 2 / (R : ℝ) ^ (1 / 3 : ℝ) := by
  refine ⟨38 * 16 ^ 4, by positivity, ?_⟩
  intro R R' s t hR hRR' hs ht
  let T := (R : ℝ) ^ (1 / 3 : ℝ)
  have hT : 1 ≤ T := Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
  have hc : T ^ 3 = R := by
    unfold T
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg R)]
    norm_num
  refine le_trans ?_ (Det.box_bound hR hRR' hT hc)
  refine le_trans (sum_le_sum fun p (_ : p ∈ s) =>
    sum_le_sum_of_subset_of_nonneg (f := detWeight p) ht (fun q _ _ => detWeight_nonneg p q)) ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    sum_nonneg fun q _ => detWeight_nonneg p q

/-- The quotient convention of `ℝ` gives a smaller or equal contribution on
the zero-determinant locus. -/
theorem det_bound_exists :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ {R R' : ℕ} {s t : Finset (ℕ × ℕ)},
      1 ≤ R → R ≤ R' →
      s ⊆ Icc R (16 * R) ×ˢ Icc R (16 * R) →
      t ⊆ Icc R' (16 * R') ×ˢ Icc R' (16 * R') →
      (∑ p ∈ s, ∑ q ∈ t, min 1 ((height ((p.2 : ℚ) / q.2) : ℝ)⁻¹ +
        ((p.2 : ℝ) + q.2) * Nat.gcd p.1 q.1 / (detAbs p q : ℝ))) ≤
          K * (R : ℝ) ^ 2 * (R' : ℝ) ^ 2 / (R : ℝ) ^ ε := by
  obtain ⟨K, hK, hb⟩ := det_bound
  refine ⟨K, 1 / 3, hK, by norm_num, ?_⟩
  intro R R' s t hR hRR' hs ht
  refine le_trans ?_ (hb hR hRR' hs ht)
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  unfold detWeight
  split
  · exact min_le_left _ _
  · exact le_rfl

end
end PPC
