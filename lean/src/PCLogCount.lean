import PCDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting equal differences using a product constraint on three positive indices. -/

open Finset Real

namespace PPC.LogTransition
noncomputable section

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

private def cube (N : ℕ) : Finset Triple :=
  Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)

private def region (N : ℕ) (L B : ℝ) : Finset Triple :=
  (cube N).filter fun z => L * ((z.1 : ℝ) * z.2.1 * z.2.2) ≤ B * (N : ℝ) ^ 3

private def rectangle (z : Triple) : Quad :=
  let t := z.1
  let h := z.2.1 - 1
  let k := z.2.2 - 1
  ((t, t + h), (t + k, t + h + k))

private def orient (q : Quad) (i : Fin 4) : Quad :=
  match i with
  | 0 => q
  | 1 => ((q.1.2, q.1.1), (q.2.2, q.2.1))
  | 2 => (q.2, q.1)
  | 3 => ((q.2.2, q.2.1), (q.1.2, q.1.1))

private lemma encode_min {N : ℕ} {v : ℕ → ℤ} {L B : ℝ}
    (bound : ∀ t h k : ℕ, 1 ≤ t → t + h + k ≤ N →
      v (t + h) + v (t + k) = v t + v (t + h + k) →
      L * ((t : ℝ) * (h + 1 : ℕ) * (k + 1 : ℕ)) ≤ B * (N : ℝ) ^ 3)
    {a b c d : ℕ} (ha : 1 ≤ a) (hd : d ≤ N) (hab : a ≤ b) (hac : a ≤ c)
    (hs : a + d = b + c) (he : v b + v c = v a + v d) :
    ∃ z ∈ region N L B, rectangle z = ((a, b), (c, d)) := by
  let h := b - a
  let k := c - a
  have hb : a + h = b := by omega
  have hc : a + k = c := by omega
  have hd' : a + h + k = d := by omega
  refine ⟨(a, h + 1, k + 1), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [cube, mem_product, mem_Icc]
    omega
  · exact bound a h k ha (by omega) (by rw [hd', hb, hc]; exact he)
  · simp only [rectangle, Nat.add_sub_cancel]
    rw [hd', hb, hc]

private lemma energy_le_region {N : ℕ} {v : ℕ → ℤ} {L B : ℝ}
    (bound : ∀ t h k : ℕ, 1 ≤ t → t + h + k ≤ N →
      v (t + h) + v (t + k) = v t + v (t + h + k) →
      L * ((t : ℝ) * (h + 1 : ℕ) * (k + 1 : ℕ)) ≤ B * (N : ℝ) ^ 3) :
    energy (near v) N ≤ 4 * ((region N L B).card : ℝ) := by
  let s := Icc 1 N ×ˢ Icc 1 N
  let equal : Quad → Prop := fun q =>
    near v q.1.1 - near v q.1.2 = near v q.2.1 - near v q.2.2
  let _ : DecidablePred equal := fun q => inferInstanceAs
    (Decidable (near v q.1.1 - near v q.1.2 = near v q.2.1 - near v q.2.2))
  have hen : energy (near v) N = (((s ×ˢ s).filter equal).card : ℝ) := by
    rw [← sum_boole, sum_product]
    rfl
  have hcard : ((s ×ˢ s).filter equal).card ≤
      ((region N L B) ×ˢ (univ : Finset (Fin 4))).card := by
    apply card_le_card_of_surjOn (fun z => orient (rectangle z.1) z.2)
    rintro ⟨⟨a,b⟩,c,d⟩ hq
    obtain ⟨hm, he⟩ := mem_filter.mp hq
    simp only [s, mem_product, mem_Icc] at hm
    have hs : (a : ℤ) - b = (c : ℤ) - d := congrFun he 0
    have hv : (a : ℤ) + v a - (b + v b) = (c : ℤ) + v c - (d + v d) := congrFun he 1
    have hmin : a ≤ b ∧ a ≤ c ∨ b ≤ a ∧ b ≤ d ∨ c ≤ d ∧ c ≤ a ∨ d ≤ c ∧ d ≤ b := by
      omega
    rcases hmin with ha | hb | hc | hd
    · obtain ⟨z, hz, hr⟩ := encode_min bound hm.1.1.1 hm.2.2.2 ha.1 ha.2
        (by omega) (by omega)
      refine ⟨(z, 0), mem_product.mpr ⟨hz, mem_univ _⟩, ?_⟩
      change orient (rectangle z) 0 = _
      rw [hr]
      rfl
    · obtain ⟨z, hz, hr⟩ := encode_min bound hm.1.2.1 hm.2.1.2 hb.1 hb.2
        (by omega) (by omega)
      refine ⟨(z, 1), mem_product.mpr ⟨hz, mem_univ _⟩, ?_⟩
      change orient (rectangle z) 1 = _
      rw [hr]
      rfl
    · obtain ⟨z, hz, hr⟩ := encode_min bound hm.2.1.1 hm.1.2.2 hc.1 hc.2
        (by omega) (by omega)
      refine ⟨(z, 2), mem_product.mpr ⟨hz, mem_univ _⟩, ?_⟩
      change orient (rectangle z) 2 = _
      rw [hr]
      rfl
    · obtain ⟨z, hz, hr⟩ := encode_min bound hm.2.2.1 hm.1.1.2 hd.1 hd.2
        (by omega) (by omega)
      refine ⟨(z, 3), mem_product.mpr ⟨hz, mem_univ _⟩, ?_⟩
      change orient (rectangle z) 3 = _
      rw [hr]
      rfl
  rw [hen, mul_comm]
  rw [card_product, card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

private lemma sum_weights (N : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∑ i ∈ Icc 1 N, (i : ℝ) ^ (-δ) ≤ (N : ℝ) ^ (1 - δ) / (1 - δ) := by
  have hp := sub_pos.mpr hd'
  rw [le_div_iff₀ hp]
  induction N with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    have hn : (n : ℝ) < ↑(n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ (1 - δ))
      (fun t => (1 - δ) * t ^ (1 - δ - 1)) hn (continuous_rpow_const hp.le).continuousOn
      (fun t ht => hasDerivAt_rpow_const (.inl ((Nat.cast_nonneg n).trans_lt ht.1).ne'))
    have hstep := Real.rpow_le_rpow_of_nonpos ((Nat.cast_nonneg n).trans_lt hx.1)
      hx.2.le (neg_nonpos.mpr hd.le)
    rw [show 1 - δ - 1 = -δ by ring,
        show (↑(n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, div_one] at hs
    rw [sum_Icc_succ_top (by omega), add_mul]
    linarith only [ih, hs, mul_le_mul_of_nonneg_left hstep hp.le]

private lemma region_weight {N : ℕ} {L B δ : ℝ} (hL : 0 < L) (hd : 0 < δ)
    {z : Triple} (hz : z ∈ region N L B) :
    L ^ δ ≤ (B * (N : ℝ) ^ 3) ^ δ *
      ((z.1 : ℝ) ^ (-δ) * ((z.2.1 : ℝ) ^ (-δ) * (z.2.2 : ℝ) ^ (-δ))) := by
  obtain ⟨hm, hprod⟩ := mem_filter.mp hz
  simp only [cube, mem_product, mem_Icc] at hm
  have ht : 0 < (z.1 : ℝ) := by exact_mod_cast (show 0 < z.1 from hm.1.1)
  have hu : 0 < (z.2.1 : ℝ) := by exact_mod_cast (show 0 < z.2.1 from hm.2.1.1)
  have hv : 0 < (z.2.2 : ℝ) := by exact_mod_cast (show 0 < z.2.2 from hm.2.2.1)
  let p := (z.1 : ℝ) * z.2.1 * z.2.2
  have hp : 0 < p := by unfold p; positivity
  have hw : p ^ (-δ) = (z.1 : ℝ) ^ (-δ) * ((z.2.1 : ℝ) ^ (-δ) * (z.2.2 : ℝ) ^ (-δ)) := by
    unfold p
    rw [Real.mul_rpow (by positivity) hv.le, Real.mul_rpow ht.le hu.le, mul_assoc]
  rw [← hw]
  calc
    _ = (L * p) ^ δ * p ^ (-δ) := by
      rw [Real.mul_rpow hL.le hp.le, mul_assoc, Real.rpow_neg hp.le,
        mul_inv_cancel₀ (by positivity : p ^ δ ≠ 0), mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hprod hd.le) (by positivity)

private lemma region_sum {N : ℕ} {L B δ : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hd : 0 < δ) (hd' : δ < 1) :
    ((region N L B).card : ℝ) * L ^ δ ≤
      (B * (N : ℝ) ^ 3) ^ δ * ((N : ℝ) ^ (1 - δ) / (1 - δ)) ^ 3 := by
  let w := fun i : ℕ => (i : ℝ) ^ (-δ)
  let W := fun z : Triple => w z.1 * (w z.2.1 * w z.2.2)
  have hc : ∑ z ∈ cube N, W z = (∑ i ∈ Icc 1 N, w i) ^ 3 := by
    simp only [cube, W, sum_product, ← mul_sum, ← sum_mul]
    ring
  calc
    _ = ∑ _z ∈ region N L B, L ^ δ := by simp
    _ ≤ ∑ z ∈ region N L B, (B * (N : ℝ) ^ 3) ^ δ * W z :=
      sum_le_sum (fun _ hz => region_weight hL hd hz)
    _ ≤ ∑ z ∈ cube N, (B * (N : ℝ) ^ 3) ^ δ * W z := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro z _ _
      unfold W w
      positivity
    _ = (B * (N : ℝ) ^ 3) ^ δ * (∑ i ∈ Icc 1 N, w i) ^ 3 := by
      rw [← mul_sum, hc]
    _ ≤ _ := by
      have hw : 0 ≤ ∑ i ∈ Icc 1 N, w i := by
        apply sum_nonneg
        intro i _
        unfold w
        positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw (sum_weights N hd hd') 3)
        (by positivity)

private lemma cancel_weights {N B δ : ℝ} (hN : 0 < N) (hB : 0 < B) :
    (B * N ^ 3) ^ δ * (N ^ (1 - δ) / (1 - δ)) ^ 3 =
      B ^ δ / (1 - δ) ^ 3 * N ^ 3 := by
  have he : (N ^ 3) ^ δ = (N ^ δ) ^ 3 := by
    rw [← Real.rpow_natCast_mul hN.le, mul_comm, Real.rpow_mul_natCast hN.le]
  have he' : N ^ δ * N ^ (1 - δ) = N := by
    rw [← Real.rpow_add hN, add_sub_cancel, Real.rpow_one]
  rw [Real.mul_rpow hB.le (by positivity), he, div_pow]
  calc
    _ = B ^ δ / (1 - δ) ^ 3 * (N ^ δ * N ^ (1 - δ)) ^ 3 := by ring
    _ = _ := by rw [he']

/-- A product bound for all equal-difference rectangles gives a fractional-power
saving for the full energy, with ordered and degenerate pairs included. -/
lemma energy_of_rectangles {N : ℕ} {v : ℕ → ℤ} {L B δ : ℝ}
    (hN : 0 < (N : ℝ)) (hL : 0 < L) (hB : 0 < B) (hd : 0 < δ) (hd' : δ < 1)
    (bound : ∀ t h k : ℕ, 1 ≤ t → t + h + k ≤ N →
      v (t + h) + v (t + k) = v t + v (t + h + k) →
      L * ((t : ℝ) * (h + 1 : ℕ) * (k + 1 : ℕ)) ≤ B * (N : ℝ) ^ 3) :
    energy (near v) N ≤ (4 * (B ^ δ / (1 - δ) ^ 3)) * (N : ℝ) ^ 3 / L ^ δ := by
  have h := region_sum (N := N) hL hB hd hd'
  rw [cancel_weights hN hB] at h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (4 * ((region N L B).card : ℝ)) * L ^ δ :=
      mul_le_mul_of_nonneg_right (energy_le_region bound) (by positivity)
    _ ≤ _ := by rw [mul_assoc, mul_assoc (4 : ℝ)]; exact mul_le_mul_of_nonneg_left h (by norm_num)

end
end PPC.LogTransition
