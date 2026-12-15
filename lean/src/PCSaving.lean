import PCProjection
import PCDiv
import PCInc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-! The height cutoffs are powers of the logarithm. At each squaring the
arbitrarily small divisor loss is charged against the same fixed slack. -/

open Filter Real
open scoped Topology

namespace PPC
noncomputable section

variable {d : ℕ} {a : ℕ → Fin d → ℤ}

theorem log_nat_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private def gain (c : ℝ) (n : ℕ) := c * (1 - (1/2:ℝ)^n)

private theorem gain_step (c : ℝ) (n : ℕ) : gain c (n+1) * 2 = c + gain c n := by
  unfold gain
  rw [pow_succ]
  ring

private theorem factor_bound (hd : 2 ≤ d) {P C c : ℝ} (hP : 0 < P) (hc : c < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → ∀ Y : ℕ, 1 ≤ Y → (Y:ℝ) ≤ L ^ P →
      ∃ b : ℝ, 0 ≤ b ∧ BinaryBound Y b ∧ b ^ d ≤ B * L ^ (C - c) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ε := (C - c) / (P * d)
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
  obtain ⟨B,hB,hb⟩ := cut_convolution ε hε
  refine ⟨B^d, by positivity, ?_⟩
  intro L hL Y hY hY'
  have hL' : 0 < L := by linarith
  refine ⟨B * (Y:ℝ)^ε, by positivity, hb Y hY, ?_⟩
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity)
    (rpow_le_rpow (by positivity) hY' hε.le) d).trans_eq ?_
  rw [← rpow_mul hL'.le, ← rpow_mul_natCast hL'.le]
  congr 1
  unfold ε
  field_simp

private theorem normalize_square {E B M X L C c : ℝ} (hL : 0 < L) (n : ℕ) :
    (E * X / L ^ C) * (B * L ^ (C - c) * (M * X / L ^ gain c n)) =
      (E * B * M) * (X / L ^ gain c (n+1)) ^ 2 := by
  rw [div_pow, ← rpow_mul_natCast hL.le, Nat.cast_ofNat, gain_step, rpow_add hL, rpow_sub hL]
  field_simp

private theorem mass_gain (hd : 2 ≤ d) (ha : CoordInj a) {C c : ℝ} (hc : c < C)
    (he : EnergyBound a C) {D : ℝ} (hD : 0 < D)
    (hfull : ∀ N : ℕ, 1 ≤ N → full a N ≤ D * (N:ℝ)^3)
    (n : ℕ) (P : ℝ) (hP : 0 < P) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, 1 ≤ Y → (Y:ℝ) ≤ log N ^ P →
      mass a N Y ≤ M * (N:ℝ)^3 / log N ^ gain c n := by
  induction n generalizing P with
  | zero =>
    refine ⟨D,hD,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    intro Y _ _
    simpa [gain] using (mass_le_full a N Y).trans (hfull N hN)
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih (P*2) (by positivity)
    obtain ⟨E,hE,hen⟩ := he
    obtain ⟨B,hB,hb⟩ := factor_bound hd hP hc
    refine ⟨√(E*B*M), by positivity, ?_⟩
    filter_upwards [hm, hen, log_nat_atTop.eventually (eventually_ge_atTop 1)] with N hmN hE' hL
    change 1 ≤ log N at hL
    have hL' : 0 < log N := by linarith
    intro Y hY hY'
    obtain ⟨b,hb0,hb1,hb2⟩ := hb (log N) hL Y hY hY'
    have hY2 : ((Y ^ 2 : ℕ):ℝ) ≤ log N ^ (P*2) := by
      rw [rpow_mul hL'.le, rpow_ofNat, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hY' _
    have hm2 := hmN (Y^2) (one_le_pow₀ hY) hY2
    have hsymm (x y : ℚ) : cut Y (x/y) = cut Y (y/x) := by
      rw [← inv_div, cut_inv]
    apply (sq_le_sq₀ (mass_nonneg _ _ _) (by positivity)).mp
    refine (mass_square ha N Y hb1 hsymm).trans ?_
    refine (mul_le_mul hE' (mul_le_mul hb2 hm2 (mass_nonneg _ _ _) (by positivity))
      (mul_nonneg (pow_nonneg hb0 _) (mass_nonneg _ _ _)) (by positivity)).trans_eq ?_
    rw [normalize_square hL' n, mul_div_assoc (√(E*B*M)), mul_pow,
      Real.sq_sqrt (by positivity)]

theorem joint_saving (hd : 2 ≤ d) (ha : CoordInj a) {C : ℝ} (hC : 1 < C)
    (he : EnergyBound a C) :
    ∃ t M : ℝ, 1 < t ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      full a N ≤ M * (N:ℝ)^3 / log N ^ t := by
  obtain ⟨K,hK,hI⟩ := incidence_bound
  obtain ⟨D,hD,hm⟩ := moment_of_incidence hK hI ha (1/2) (by norm_num)
  obtain ⟨c,hc,hc'⟩ := exists_between hC
  have ht : Tendsto (gain c) atTop (𝓝 c) := by
    unfold gain
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))))
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  let t := gain c n
  change 1 < t at hn
  obtain ⟨M,hM,hcut⟩ := mass_gain hd ha hc' he hD
    (full_le_moment hd (by norm_num) le_rfl hm) n (2*t+1) (by linarith)
  refine ⟨t,M+D,hn,by positivity,?_⟩
  filter_upwards [hcut, log_nat_atTop.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1:ℕ)] with N hmass hL hN
  change 2 ≤ log N at hL
  have hl : 1 ≤ log N := by linarith
  have hp : 0 < log N := by linarith
  let Y := ⌈log N ^ (2*t)⌉₊
  have hlo : log N ^ (2*t) ≤ (Y:ℝ) := Nat.le_ceil _
  have h1 := Real.one_le_rpow hl (by linarith : 0 ≤ 2*t)
  have hY : 1 ≤ Y := by exact_mod_cast h1.trans hlo
  have hhi : (Y:ℝ) ≤ log N ^ (2*t+1) := by
    rw [rpow_add hp, rpow_one]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ log N ^ (2*t))).le.trans (by nlinarith)
  have hroot : log N ^ t ≤ (Y:ℝ) ^ (1/2:ℝ) := by
    have h := rpow_le_rpow (by positivity) hlo (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [← rpow_mul hp.le, show 2*t*(1/2) = t by ring] at h
  refine (full_le_truncated hd ha (by norm_num) le_rfl hm N Y hN hY).trans ?_
  rw [add_mul, add_div]
  refine add_le_add (hmass Y hY hhi) ?_
  rw [div_eq_inv_mul (D * (N:ℝ)^3)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hroot) (by positivity)

end
end PPC
