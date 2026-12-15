import PCSplit
import PCBudget
import PCStein
import PCFourth
import PCTenth

/-! Scalar counting estimates at an arbitrary fixed multiple of the sample size. -/

open MeasureTheory Finset Filter Real

namespace PPC.Scalar
noncomputable section
open Stein

theorem bad_card {c t : ℝ} (hc : exp 1 < c) (hu : c - 1 - c * log c ≤ -t)
    (ho : Tenth.OddBound c) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X →
      ((bad c X).card:ℝ) ≤ B * (X:ℝ) / (1 + log X)^t := by
  obtain ⟨B,hB,h⟩ := ho
  refine ⟨B,hB,fun X hX => ?_⟩
  let L := 1 + log X
  have hl : 1 ≤ L := le_add_of_nonneg_right (log_natCast_nonneg X)
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hc' := one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1) |>.trans hc
  have he : L ^ (c * log c) = c ^ (c * log L) := by
    rw [rpow_def_of_pos hl', rpow_def_of_pos (by linarith : 0 < c)]
    congr 1
    ring
  have hw (m : ℕ) (hm : m ∈ bad c X) : L ^ (c * log c) ≤ c ^ oddOmega m := by
    obtain ⟨hin, hbad⟩ := mem_sdiff.mp hm
    have hlo : c * log L ≤ (oddOmega m:ℝ) :=
      le_of_not_ge (fun hle => hbad (mem_filter.mpr ⟨hin, hle⟩))
    rw [he, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hc'.le hlo
  have hsum : ((bad c X).card:ℝ) * L ^ (c * log c) ≤ B * X * L ^ (c-1) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum hw).trans (le_trans (sum_le_sum_of_subset_of_nonneg
      sdiff_subset (fun i _ _ => ?_)) (h X hX))
    exact pow_nonneg (by linarith) _
  calc
    _ ≤ B * X * L ^ (c - 1 - c * log c) := by
      rw [rpow_sub hl', ← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr hsum
    _ ≤ B * X * L ^ (-t) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hl hu) (by positivity)
    _ = _ := by rw [rpow_neg hl'.le, ← div_eq_mul_inv]

private theorem energy_at_scale {a : ℕ → ℤ} {C : ℝ} (hC : 0 < C)
    (he : EnergyBound a C) (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop,
      R2 (pairs N) (gap a) ≤ E * (N:ℝ)^3 / (1 + log (k*N:ℕ))^C := by
  obtain ⟨E,hE,h⟩ := he
  have hkl := log_natCast_nonneg k
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨2 * E * (2 + log k)^C, by positivity, ?_⟩
  filter_upwards [h, log_nat_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hN hl hn
  change 1 ≤ log N at hl
  have hn' : (0:ℝ) < N := by positivity
  have hL : 0 < log N := by linarith
  have hl' : 0 < 1 + log (k*N:ℕ) := add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)
  have hscale : 1 + log (k*N:ℕ) ≤ (2 + log k) * log N := by
    rw [Nat.cast_mul, log_mul hk'.ne' hn'.ne']
    nlinarith
  refine (R2_bound a N).trans ((mul_le_mul_of_nonneg_left hN zero_le_two).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hl'.le hscale hC.le) (by positivity :
    0 ≤ 2 * (E * (N:ℝ)^3))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hL.le]
  ring

private theorem fifth_bound {E R T N X L C m t : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) (hX : 0 < X)
    (hl : 1 ≤ L) (h : -3*C + 1 + m ≤ -(5*t)) :
    (E * N^3 / L^C)^3 * (R * N^6 * L) * (T * X^5 * L^m) ≤
    (E^3 * R * T + 1)^5 * (N^3 * X / L^t)^5 := by
  have hl' := zero_lt_one.trans_le hl
  have hconst : E^3 * R * T ≤ (E^3 * R * T + 1)^5 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide))
  calc
    _ = E^3 * R * T * L ^ (-3*C + 1 + m) * (N^3 * X)^5 := by
      rw [rpow_add hl', rpow_add hl', rpow_one, neg_mul, mul_comm (3:ℝ) C,
        rpow_neg hl'.le, rpow_mul hl'.le, rpow_ofNat]
      ring
    _ ≤ (E^3 * R * T + 1)^5 * L ^ (-(5*t)) * (N^3 * X)^5 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hconst
        (rpow_le_rpow_of_exponent_le hl h) (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [rpow_neg hl'.le, mul_comm (5:ℝ) t, rpow_mul hl'.le, rpow_ofNat]
      ring

theorem good_count {a : ℕ → ℤ} (ha : Function.Injective a) {C c t : ℝ}
    (hC : 0 < C) (he : EnergyBound a C) (hc : exp 1 < c) (hc' : c < 3)
    (hg : -3*C + 1 + momentExponent c ≤ -(5*t))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      M (pairs N) (gap a) (good c (k*N)) ≤ B * (N:ℝ)^4 / (1 + log (k*N:ℕ))^t := by
  obtain ⟨E,hE,h2⟩ := energy_at_scale hC he k hk
  obtain ⟨R,hR,h4⟩ := R4_bound
  obtain ⟨T,hT,h10⟩ := F10_good hc hc'
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨(E^3*R*T+1)*k, by positivity, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 1] with N h2N hN
  have hX := Nat.mul_le_mul hk hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hx : (0:ℝ) < (k*N:ℕ) := by exact_mod_cast hX
  let L := 1 + log (k*N:ℕ)
  have hl : 1 ≤ L := le_add_of_nonneg_right (log_natCast_nonneg _)
  have hl' := zero_lt_one.trans_le hl
  have h4N : R4 (pairs N) (gap a) ≤ R * (N:ℝ)^6 * L := by
    refine (h4 a ha N).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add le_rfl (log_le_log hn (by exact_mod_cast Nat.le_mul_of_pos_left N hk))
  have hn2 : 0 ≤ R2 (pairs N) (gap a) := by
    unfold R2
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have hn4 : 0 ≤ R4 (pairs N) (gap a) := by
    unfold R4
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split <;> norm_num
  have hn10 : 0 ≤ F10 (good c (k*N)) := by
    unfold F10
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have hbase := M_pow_five_le (pairs N) (gap a) (good c (k*N))
    (fun p hp => Int.natAbs_pos.mpr (sub_ne_zero.mpr (ha.ne (mem_filter.mp hp).2)))
    (fun h hh => (mem_Icc.mp (mem_filter.mp hh).1).1)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  refine hbase.trans ?_
  have h22 : R2 (pairs N) (gap a) ≤ E * (N:ℝ)^3 / L^C := h2N
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hn2 h22 3) h4N hn4
    (by positivity)) (h10 _ hX) hn10 (by positivity)).trans ?_
  refine (fifth_bound hE hR hT hn hx hl hg).trans_eq ?_
  rw [← mul_pow, Nat.cast_mul]
  congr 1
  unfold L
  push_cast
  ring

end
end PPC.Scalar
