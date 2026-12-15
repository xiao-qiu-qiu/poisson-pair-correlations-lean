import PCDefs
import PCDivisor
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The one-coordinate convolution estimate in §3 of `JointPoisson.tex`. -/

open Finset
namespace PPC

@[simp] theorem height_inv (q : ℚ) : height q⁻¹ = height q := by
  by_cases hq : q = 0
  · simp [hq]
  rw [height, height, Rat.den_inv_of_ne_zero hq, Rat.num_inv, Int.natAbs_mul,
    Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.mpr hq), Int.natAbs_natCast, one_mul, max_comm]

@[simp] theorem cut_inv (Y : ℕ) (q : ℚ) : cut Y q⁻¹ = cut Y q := by
  simp [cut]

private def cancellation (t q : ℚ) : ℕ :=
  (q.num * (t / q).num).natAbs.gcd (q.den * (t / q).den)

private lemma cancellation_pos (t q : ℚ) : 0 < cancellation t q :=
  Nat.gcd_pos_of_pos_right _ (Nat.mul_pos q.den_pos (t / q).den_pos)

private lemma cancelled_num (t : ℚ) {q : ℚ} (hq : q ≠ 0) :
    q.num.natAbs * (t / q).num.natAbs = t.num.natAbs * cancellation t q := by
  simpa only [mul_div_cancel₀ _ hq, Int.natAbs_mul, Int.natAbs_natCast, cancellation] using
    congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd q (t / q))

private lemma cancelled_den (t : ℚ) {q : ℚ} (hq : q ≠ 0) :
    q.den * (t / q).den = t.den * cancellation t q := by
  have h := Rat.den_mul_den_eq_den_mul_gcd q (t / q)
  rw [mul_div_cancel₀ _ hq] at h
  exact h

private lemma cancelled_height (t : ℚ) {q : ℚ} (hq : q ≠ 0) :
    height t * cancellation t q ≤ height q * height (t / q) := by
  unfold height
  rw [← Nat.mul_max_mul_right, ← cancelled_num t hq, ← cancelled_den t hq]
  exact max_le (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

/-- The sign and the two positive divisors recover the reduced rational. -/
private lemma fiber_card {t : ℚ} (ht : t ≠ 0) {g : ℕ} (hg : 0 < g)
    (u : Finset ℚ) (hu : ∀ q ∈ u, q ≠ 0 ∧ cancellation t q = g) :
    u.card ≤ 2 * ((t.num.natAbs * g).divisors.card * (t.den * g).divisors.card) := by
  let v := (univ : Finset Bool) ×ˢ
    ((t.num.natAbs * g).divisors ×ˢ (t.den * g).divisors)
  suffices u.card ≤ v.card by simpa [v] using this
  refine card_le_card_of_injOn (fun q : ℚ => (decide (q.num < 0), q.num.natAbs, q.den)) ?_ ?_
  · intro q hq
    obtain ⟨hne, rfl⟩ := hu q hq
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨⟨_, (cancelled_num t hne).symm⟩,
        mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht)) hg.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨_, (cancelled_den t hne).symm⟩,
        mul_ne_zero t.den_ne_zero hg.ne'⟩
  · intro q _ r _ h
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    exact Rat.ext (by omega) h.2.2

private lemma fiber_weight {Y : ℕ} {t q : ℚ} (ht : t ≠ 0) (hq : q ≠ 0)
    (hy : height q ≤ Y) (hz : height (t / q) ≤ Y) :
    cut Y q * cut Y (t / q) ≤ cut (Y ^ 2) t * (cancellation t q : ℝ)⁻¹ := by
  have hp : 0 < height t := t.den_pos.trans_le (le_max_right _ _)
  have hg := cancellation_pos t q
  have hm := cancelled_height t hq
  have hty : height t ≤ Y ^ 2 :=
    (Nat.le_mul_of_pos_right _ hg).trans (hm.trans (by simpa [sq] using Nat.mul_le_mul hy hz))
  rw [cut, ite_eq_left ⟨hq, hy⟩, cut, ite_eq_left ⟨div_ne_zero ht hq, hz⟩,
    cut, ite_eq_left ⟨ht, hty⟩, ← mul_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hm)

private lemma fiber_card_bound {Y g : ℕ} {t : ℚ} (ht : t ≠ 0) (hg : 0 < g)
    (hgY : height t * g ≤ Y ^ 2) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ n : ℕ, 0 < n → n ≤ Y ^ 2 → (n.divisors.card : ℝ) ≤ B)
    (u : Finset ℚ) (hu : ∀ q ∈ u, q ≠ 0 ∧ cancellation t q = g) :
    (u.card : ℝ) ≤ 2 * B ^ 2 := by
  have hn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)
  have ha := hd _ (Nat.mul_pos hn hg) ((Nat.mul_le_mul_right g (le_max_left _ _)).trans hgY)
  have hb := hd _ (Nat.mul_pos t.den_pos hg) ((Nat.mul_le_mul_right g (le_max_right _ _)).trans hgY)
  calc
    _ ≤ 2 * (((t.num.natAbs * g).divisors.card : ℝ) * (t.den * g).divisors.card) := by
      exact_mod_cast fiber_card ht hg u hu
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) hB) (by norm_num)

private lemma sum_by_cancellation {Y : ℕ} {t : ℚ} (ht : t ≠ 0) (s : Finset ℚ)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ n : ℕ, 0 < n → n ≤ Y ^ 2 → (n.divisors.card : ℝ) ≤ B) :
    ∑ q ∈ s, cut Y q * cut Y (t / q) ≤
      2 * B ^ 2 * (∑ g ∈ Icc 1 (Y ^ 2 / height t), (g : ℝ)⁻¹) * cut (Y ^ 2) t := by
  let u := s.filter fun q => q ≠ 0 ∧ height q ≤ Y ∧ height (t / q) ≤ Y
  have hsum : ∑ q ∈ u, cut Y q * cut Y (t / q) = ∑ q ∈ s, cut Y q * cut Y (t / q) := by
    refine sum_subset (filter_subset _ _) fun q hq hn => ?_
    unfold cut
    split_ifs with h k
    · exact (hn (mem_filter.mpr ⟨hq, h.1, h.2, k.2⟩)).elim
    all_goals simp
  have hp : 0 < height t := t.den_pos.trans_le (le_max_right _ _)
  have hm : ∀ q ∈ u, cancellation t q ∈ Icc 1 (Y ^ 2 / height t) := by
    intro q hq
    obtain ⟨hne, hy, hz⟩ := (mem_filter.mp hq).2
    refine mem_Icc.mpr ⟨cancellation_pos t q, (Nat.le_div_iff_mul_le hp).mpr ?_⟩
    rw [mul_comm, sq]
    exact (cancelled_height t hne).trans (Nat.mul_le_mul hy hz)
  rw [← hsum, ← sum_fiberwise_of_maps_to hm, mul_sum, sum_mul]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hg0, hle⟩ := mem_Icc.mp hg
  have hgY : height t * g ≤ Y ^ 2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp hle
  let v := u.filter fun q => cancellation t q = g
  have hc : (v.card : ℝ) ≤ 2 * B ^ 2 := by
    apply fiber_card_bound ht hg0 hgY hB hd
    intro q hq
    obtain ⟨hqu, he⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp hqu).2.1, he⟩
  have hcut : 0 ≤ cut (Y ^ 2) t := by unfold cut; split <;> positivity
  calc
    _ ≤ v.card • (cut (Y ^ 2) t * (g : ℝ)⁻¹) := by
      refine sum_le_card_nsmul _ _ _ fun q hq => ?_
      obtain ⟨hqu, he⟩ := mem_filter.mp hq
      obtain ⟨hne, hy, hz⟩ := (mem_filter.mp hqu).2
      rw [← he]
      exact fiber_weight ht hne hy hz
    _ ≤ 2 * B ^ 2 * (cut (Y ^ 2) t * (g : ℝ)⁻¹) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private lemma reciprocal_sum_bound {ν : ℝ} (hν : 0 < ν) {M N : ℕ} (hM : M ≤ N)
    (hN : 1 ≤ N) :
    ∑ g ∈ Icc 1 M, (g : ℝ)⁻¹ ≤ (1 + ν⁻¹) * (N : ℝ) ^ ν := by
  calc
    _ ≤ ∑ g ∈ Icc 1 N, (g : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hM) (by intros; positivity)
    _ ≤ 1 + Real.log N := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log N
    _ ≤ (N : ℝ) ^ ν + (N : ℝ) ^ ν / ν :=
      add_le_add (Real.one_le_rpow (by exact_mod_cast hN) hν.le)
        (Real.log_le_rpow_div (Nat.cast_nonneg N) hν)
    _ = _ := by ring

/-- A uniform one-coordinate bound for the second multiplicative convolution.
The two divisor counts and the harmonic sum each cost `(Y²)^(ε/6)`. -/
theorem cut_convolution (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ), 1 ≤ Y → ∀ (t : ℚ), t ≠ 0 → ∀ (s : Finset ℚ),
      ∑ q ∈ s, cut Y q * cut Y (t / q) ≤ C * (Y : ℝ) ^ ε * cut (Y ^ 2) t := by
  let ν := ε / 6
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨D, hD, hd⟩ := divisor_bound ν hν
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨2 * D ^ 2 * (1 + ν⁻¹), by positivity, ?_⟩
  intro Y hY t ht s
  let R := ((Y ^ 2 : ℕ) : ℝ) ^ ν
  have hR : 0 ≤ R := by unfold R; positivity
  have hdY (n : ℕ) (hn : 0 < n) (hle : n ≤ Y ^ 2) : (n.divisors.card : ℝ) ≤ D * R :=
    (hd n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hle) hν.le) hD0.le)
  have hpow : R ^ 3 = (Y : ℝ) ^ ε := by
    unfold R
    rw [Nat.cast_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg Y)]
    congr 1
    unfold ν
    push_cast
    ring
  have hcut : 0 ≤ cut (Y ^ 2) t := by unfold cut; split <;> positivity
  refine (sum_by_cancellation ht s (mul_nonneg hD0.le hR) hdY).trans ?_
  apply mul_le_mul_of_nonneg_right _ hcut
  calc
    _ ≤ 2 * (D * R) ^ 2 * ((1 + ν⁻¹) * R) :=
      mul_le_mul_of_nonneg_left
        (reciprocal_sum_bound hν (Nat.div_le_self _ _) (one_le_pow₀ hY)) (by positivity)
    _ = 2 * D ^ 2 * (1 + ν⁻¹) * R ^ 3 := by ring
    _ = _ := by rw [hpow]

end PPC
