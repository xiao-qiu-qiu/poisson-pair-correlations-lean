import PCMixed
import PCVariance
import PCLift

/-! Pair events for a rational box. Their centres can depend on the ordered pair. -/

open MeasureTheory Finset Filter Real

namespace PPC
noncomputable section

variable {d N : ℕ} {a : ℕ → Fin d → ℤ} {p q : ℕ × ℕ} {r : Fin d → ℝ}

def boxEvent (a : ℕ → Fin d → ℤ) (c : ℕ × ℕ → Torus d) (r : Fin d → ℝ)
    (p : ℕ × ℕ) : Set (Torus d) :=
  Set.univ.pi fun i => arc (a p.1 i - a p.2 i) (c p i) (r i)

theorem boxEvent_measurable (c : ℕ × ℕ → Torus d) (p : ℕ × ℕ) :
    MeasurableSet (boxEvent a c r p) :=
  (measurableSet_pi (Set.to_countable _)).mpr (.inl fun _ _ => arc_measurable _ _ _)

private theorem coord_ne (ha : CoordInj a) (hp : p ∈ pairs N) (i : Fin d) :
    a p.1 i - a p.2 i ≠ 0 := sub_ne_zero.mpr ((ha i).ne (mem_filter.mp hp).2)

private theorem volume_rect (E : Fin d → Set Circle) :
    volume.real (Set.univ.pi E) = ∏ i, volume.real (E i) := by
  rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  rfl

theorem boxEvent_volume (ha : CoordInj a) (hp : p ∈ pairs N)
    (hr : ∀ i, 0 < r i ∧ r i < 1/2) (c : ℕ × ℕ → Torus d) :
    volume.real (boxEvent a c r p) = ∏ i, 2 * r i := by
  rw [boxEvent, volume_rect]
  exact prod_congr rfl fun i _ => arc_volume (coord_ne ha hp i) _ (hr i).1 (hr i).2

theorem boxEvent_cov (ha : CoordInj a) (hp : p ∈ pairs N) (hq : q ∈ pairs N)
    (hr : ∀ i, 0 < r i ∧ r i < 1/2) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : ∀ i, 2 * r i ≤ η) (c : ℕ × ℕ → Torus d) :
    cov volume (boxEvent a c r p) (boxEvent a c r q) ≤
      (∏ i, 2 * r i) * ((∏ i, weight a p q i) + 2^d * η * ∑ i, weight a p q i) := by
  let E := fun p : ℕ × ℕ => fun i => arc (a p.1 i - a p.2 i) (c p i) (r i)
  have he : boxEvent a c r p ∩ boxEvent a c r q =
      Set.univ.pi (fun i => E p i ∩ E q i) := by
    ext α
    simp only [boxEvent, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_const, E,
      forall_and]
  have hi : volume.real (boxEvent a c r p ∩ boxEvent a c r q) ≤
      (∏ i, 2 * r i) * ∏ i, (2 * r i + weight a p q i) := by
    rw [he, volume_rect, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => measureReal_nonneg) fun i _ => ?_
    refine (arc_inter_le (coord_ne ha hp i) (coord_ne ha hq i) (c p i) (c q i)
      (hr i).1 (hr i).2).trans_eq ?_
    rw [mul_add, sq]
    rfl
  rw [cov, boxEvent_volume ha hp hr, boxEvent_volume ha hq hr]
  refine (sub_le_sub hi le_rfl).trans ?_
  rw [← mul_sub]
  have hpos (i) : 0 ≤ 2 * r i := mul_nonneg zero_le_two (hr i).1.le
  exact mul_le_mul_of_nonneg_left
    (mixed_product _ _ hη hη' hpos hs (weight_nn a p q) (weight_le_one a p q))
    (prod_nonneg fun i _ => hpos i)

theorem boxEvent_sum (ha : CoordInj a) (hr : ∀ i, 0 < r i ∧ r i < 1/2)
    {δ D : ℝ} (hδ : 0 < δ) (hm : Moment a δ D) (hN : 1 ≤ N)
    (hs : ∀ i, 2 * r i ≤ ((N:ℝ)^δ)⁻¹ ^ 2) (c : ℕ × ℕ → Torus d) :
    (∑ p ∈ pairs N, ∑ q ∈ pairs N, cov volume (boxEvent a c r p) (boxEvent a c r q)) ≤
      (∏ i, 2 * r i) * (full a N + 2^d * (D + d) * (N:ℝ)^3 / (N:ℝ)^δ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ)^δ := by have := zero_lt_one.trans_le hN'; positivity
  have hη : ((N:ℝ)^δ)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_rpow hN' hδ.le))
  refine le_trans (sum_le_sum fun p hp => sum_le_sum fun q hq =>
    boxEvent_cov ha hp hq hr (by positivity) hη hs c) ?_
  simp only [← mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => mul_nonneg zero_le_two (hr i).1.le)
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (single_weight_sum hδ hm hN)
    (by positivity : 0 ≤ (2:ℝ)^d * ((N:ℝ)^δ)⁻¹ ^ 2)).trans_eq ?_
  field_simp

theorem log_le_power (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, log N ^ t ≤ (N:ℝ)^δ := by
  have he := ((isLittleO_log_rpow_rpow_atTop t hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos
  filter_upwards [he] with N h
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul, abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg N) δ)] at h
  exact (le_abs_self _).trans h

private theorem centered_subset {V ε : ℝ} (hN : 1 ≤ N) (hb : V / (N:ℝ) ≤ ε/2) (hv : 0 < V)
    (A : ℕ × ℕ → Set (Torus d)) (hm : ∀ p ∈ pairs N, volume.real (A p) = V / N) :
    {α | ε ≤ |1 / (N:ℝ) * hits (pairs N) A α - V|} ⊆
      {α | (N:ℝ) * (ε/2) ≤ |hits (pairs N) A α - ∑ p ∈ pairs N, volume.real (A p)|} := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsum : ∑ p ∈ pairs N, volume.real (A p) = (N:ℝ) * V - V := by
    rw [sum_congr rfl hm, sum_const, nsmul_eq_mul, pairs_card, Nat.cast_mul,
      Nat.cast_sub hN, Nat.cast_one]
    field_simp
  intro α hα
  simp only [Set.mem_ofPred_eq, hsum] at hα ⊢
  rw [le_abs] at hα ⊢
  rw [div_le_iff₀ hN'] at hb
  rcases hα with h | h
  · left
    field_simp at h
    nlinarith
  · right
    field_simp at h
    nlinarith

theorem box_probability (hd : 2 ≤ d) (ha : CoordInj a) {C : ℝ} (hC : 1 < C)
    (he : EnergyBound a C) (b : ℕ → Torus d) (γ : Torus d) {θ : Fin d → ℝ}
    (hθ : Scaling θ) (l u : Fin d → ℚ) (hlu : ∀ i, l i < u i) (ε : ℝ) (hε : 0 < ε) :
    ∃ t K : ℝ, 1 < t ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      volume.real {α | ε ≤ |samples (liftDiff (points a b α) γ) θ (qbox l u) N -
        boxVol l u|} ≤ K / (log N)^t := by
  obtain ⟨δ, hδ, _, hd'⟩ := common_power hθ
  obtain ⟨K, hK, hI⟩ := incidence_bound
  obtain ⟨D, hD, hm⟩ := moment_of_incidence hK hI ha δ hδ
  obtain ⟨t,M,ht,hM,hf⟩ := joint_saving hd ha hC he
  let V := boxVol l u
  have hv : 0 < V := prod_pos fun i _ => sub_pos.mpr (by exact_mod_cast hlu i)
  refine ⟨t, V * (M + 2^d * (D+d)) / (ε/2)^2, ht, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hf, rad_small hlu hδ hd',
    samples_qbox_eq_arcs a b γ hθ hlu, log_le_power t hδ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (V / (ε/2)))]
    with N hN hfN hr hc hlog hb
  obtain ⟨c,hc⟩ := hc
  have hn : 1 ≤ N := by omega
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl : 0 < log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hr' := fun i => And.intro (hr i).1 (hr i).2.1
  let A := boxEvent a c (rad l u θ N)
  have hμ (p) (hp : p ∈ pairs N) : volume.real (A p) = V / N :=
    (boxEvent_volume ha hp hr' c).trans (prod_rad hθ _ _ hn)
  have hb' : V / N ≤ ε/2 := by
    rw [div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp hb
  simp_rw [hc]
  refine le_trans (measureReal_mono (centered_subset hn hb' hv A hμ)) ?_
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((N:ℝ)*(ε/2))^2)).mp
  refine (finite_chebyshev (pairs N) A (fun p _ => boxEvent_measurable c p)
    (by positivity : 0 ≤ (N:ℝ)*(ε/2))).trans ?_
  refine (boxEvent_sum ha hr' hδ hm hn (fun i => (hr i).2.2) c).trans ?_
  rw [prod_rad hθ _ _ hn]
  have hterm := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (2:ℝ)^d * (D+d) * (N:ℝ)^3) (by positivity) hlog
  refine (mul_le_mul_of_nonneg_left (add_le_add hfN hterm)
    (by positivity : 0 ≤ V / N)).trans_eq ?_
  field_simp

end
end PPC
