import PCCounts
import PCFejer

/-! Uniform scalar deviation bounds for finite bands and then for shrinking arcs. -/

open Finset Real Filter MeasureTheory

namespace PPC.Scalar
noncomputable section

variable {a : ℕ → ℤ} {C : ℝ}

private theorem combine {N k : ℕ} {G H L t B ε U V : ℝ}
    (hn : 0 < (N:ℝ)) (hl : 0 < L) (ht : 0 < t) (hε : 0 < ε) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hlog : 0 < log N) (hle : log N ≤ L)
    (hg : G ≤ U * (N:ℝ)^4 / L^t) (hb : H ≤ V * ↑(k*N) / L^t) :
    ((2*(B/N))^2 * G) / ((N:ℝ)*(ε/2))^2 + (H * (2*(B/N) * (2*N))) / ((N:ℝ)*(ε/2)) ≤
      (16*B^2*U/ε^2 + 8*B*V*k/ε) / (log N)^t := by
  calc
    _ ≤ ((2*(B/N))^2 * (U * (N:ℝ)^4 / L^t)) / ((N:ℝ)*(ε/2))^2 +
      ((V * ↑(k*N) / L^t) * (2*(B/N) * (2*N))) / ((N:ℝ)*(ε/2)) := by gcongr
    _ = (16*B^2*U/ε^2 + 8*B*V*k/ε) / L^t := by
      push_cast
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_rpow hlog.le hle ht.le)

theorem band_probability (ha : Function.Injective a)
    (hC : 5*exp 1*log 5/3-1 < C) (he : EnergyBound a C)
    (b : ℕ → Circle) (k : ℕ) (hk : 1 ≤ k) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ t K : ℝ, 1 < t ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℤ → ℂ,
      (∀ h, ‖f h‖ ≤ B / N) →
      volume.real {x | ε ≤ |polyCount a b N (k*N) f x - ((N:ℝ)-1)*(f 0).re|} ≤
        K / (log N)^t := by
  have hlog : 1 < log 5 := (lt_log_iff_exp_lt (by norm_num)).mpr
    (exp_one_lt_three.trans (by norm_num))
  have hCp : 0 < C := by nlinarith [exp_one_gt_two]
  obtain ⟨c,hc,hc',hm⟩ := budget hC
  obtain ⟨t,ht,hu,hg⟩ := budget_powers hc hm
  have hc2 := exp_one_gt_two.trans hc
  obtain ⟨U,hU,hgood⟩ := good_count ha hCp he hc hc' hg k hk
  obtain ⟨V,hV,hbad⟩ := bad_card hc hu (oddOmega_mean _ (by linarith) hc')
  refine ⟨t,16*B^2*U/ε^2 + 8*B*V*k/ε,ht,by positivity,?_⟩
  filter_upwards [hgood, eventually_gt_atTop (1:ℕ)] with N hn hN
  intro f hf
  have hl := log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hl' : log N ≤ 1 + log (k*N:ℕ) := by
    exact le_trans (log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hk))
      (le_add_of_nonneg_left zero_le_one)
  exact (polyCount_prob a b ha hN.le (k*N) c (fun h _ => hf h) hε).trans
    (combine (by positivity) (hl.trans_le hl') (by linarith) hε hB hU hV hl hl' hn
      (hbad _ (Nat.mul_le_mul hk hN.le)))

def arcCount (a : ℕ → ℤ) (b : ℕ → Circle) (N : ℕ) (w : ℝ) (y : Circle) (x : Param) :=
  (1/(N:ℝ)) * ∑ p ∈ pairs N, (Metric.ball y (w/(2*N))).indicator (1 : Circle → ℝ)
    (val a b x p.1 - val a b x p.2)

private theorem center_error {w ε : ℝ} (hw : 0 < w)
    {N : ℕ} (hn : 1 ≤ N) (hw' : w / (N:ℝ) ≤ ε/4) {z : ℂ}
    (hz : ‖z - (w / N : ℝ)‖ ≤ ε/4/N) :
    |((N:ℝ)-1)*z.re-w| ≤ ε/2 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hr := (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  rw [show ((N:ℝ)-1)*z.re-w = ((N:ℝ)-1)*(z.re-w/N)-w/N by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn'), abs_of_pos (by positivity : 0 < w/N)]
  have he := mul_le_mul (sub_le_self (N:ℝ) zero_le_one) hr (abs_nonneg _) hp.le
  rw [mul_div_cancel₀ _ hp.ne'] at he
  linarith

theorem arc_probability (ha : Function.Injective a)
    (hC : 5*exp 1*log 5/3-1 < C) (he : EnergyBound a C)
    (b : ℕ → Circle) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ t K : ℝ, 1 < t ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ y : Circle,
      volume.real {x | ε ≤ |arcCount a b N w y x - w|} ≤ K / (log N)^t := by
  obtain ⟨k,hk,B,hB,h⟩ := exists_trig_sandwich hw (by positivity : 0 < ε/4)
  obtain ⟨t,K,ht,hK,hp⟩ := band_probability ha hC he b k hk hB (by positivity : 0 < ε/2)
  refine ⟨t,K+K,ht,by positivity,?_⟩
  filter_upwards [h,hp,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (w/(ε/4)))]
    with N hs hprob hn hw'
  intro y
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hwidth : w / (N:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/4)).mp hw'
  obtain ⟨lo,hi,hlo,hhi,hl0,hh0,hsand⟩ := hs y
  have hlow (x : Param) : polyCount a b N (k*N) lo x ≤ arcCount a b N w y x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => (hsand _).1) (by positivity)
  have hhigh (x : Param) : arcCount a b N w y x ≤ polyCount a b N (k*N) hi x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => (hsand _).2) (by positivity)
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (hprob lo hlo) (hprob hi hhi)))
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs] at hx ⊢
  have hl := abs_le.mp (center_error hw hn hwidth hl0)
  have hu := abs_le.mp (center_error hw hn hwidth hh0)
  rcases hx with hpos | hneg
  · exact Or.inr (Or.inl (by linarith [hhigh x]))
  · exact Or.inl (Or.inr (by linarith [hlow x]))

end
end PPC.Scalar
