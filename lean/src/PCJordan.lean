import PCJordanApprox

/-! From convergence on rational open boxes to all bounded Jordan measurable windows. -/

open MeasureTheory Filter Set
open scoped Topology

namespace PPC

variable {d : ℕ}

private theorem exists_qbox_superset {B : Set (Fin d → ℝ)} (hb : Bornology.IsBounded B) :
    ∃ l u, B ⊆ qbox l u := by
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨q, hq⟩ := exists_rat_gt r
  refine ⟨fun _ => -q, fun _ => q, fun x hx i => ?_⟩
  have hi := (dist_le_pi_dist x 0 i).trans_lt ((Metric.mem_ball.mp (hr hx)).trans hq)
  simpa [Real.dist_eq, abs_lt] using hi

/-- Use the interior for the lower bound and the open complement of the closure
inside one enclosing rational box for the upper bound. -/
theorem tendsto_of_qbox {F : ℕ → Set (Fin d → ℝ) → ℝ}
    (hF : BoundedContent F)
    (hbox : ∀ l u, Tendsto (fun N => F N (qbox l u)) atTop (𝓝 (volume.real (qbox l u))))
    {B : Set (Fin d → ℝ)} (hB : Bornology.IsBounded B)
    (hfrontier : volume (frontier B) = 0) :
    Tendsto (fun N => F N B) atTop (𝓝 (volume.real B)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rw [← measureReal_congr (interior_ae_eq_of_null_frontier hfrontier)] at ha
    filter_upwards [Jordan.eventually_lt_open hF hbox isOpen_interior
      (hB.subset interior_subset) ha] with N hN
    exact hN.trans_le (hF.mono N _ _ hB interior_subset)
  · intro b hb
    obtain ⟨l, u, hsub⟩ := exists_qbox_superset hB.closure
    let Q := qbox l u
    have hQ : Bornology.IsBounded Q := isBounded_qbox _ _
    have hV : IsOpen (Q \ closure B) := (isOpen_qbox _ _).sdiff isClosed_closure
    have hv : volume.real Q - b < volume.real (Q \ closure B) := by
      rw [measureReal_sdiff hsub isClosed_closure.measurableSet hQ.measure_lt_top.ne,
        measureReal_congr (closure_ae_eq_of_null_frontier hfrontier)]
      exact sub_lt_sub_left hb _
    obtain ⟨a, ha, ha'⟩ := exists_between hv
    have hlarge : volume.real Q < b + a := by linarith only [ha]
    filter_upwards [(hbox l u).eventually_lt_const hlarge,
      Jordan.eventually_lt_open hF hbox hV (hQ.subset sdiff_subset) ha'] with N hN hN'
    have hsum := hF.union N (closure B) (Q \ closure B) hB.closure
      (hQ.subset sdiff_subset) disjoint_sdiff_right
    rw [union_sdiff_cancel hsub] at hsum
    apply (hF.mono N _ _ hB.closure subset_closure).trans_lt
    change F N Q < b + a at hN
    linarith only [hsum, hN, hN']

theorem samples_boundedContent (z : ℕ × ℕ → Fin d → ℝ) (θ : Fin d → ℝ) :
    BoundedContent (fun N B => samples z θ B N) := by
  classical
  constructor
  · intro N
    simp [samples]
  · intro N A _
    unfold samples
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  · intro N A B _ hsub
    unfold samples
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
    split
    · rename_i hp
      simp [hsub hp]
    · split <;> norm_num
  · intro N A B _ _ hd
    unfold samples
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    by_cases hx : (fun i => (N : ℝ) ^ θ i * z p i) ∈ A
    · simp [hx, disjoint_left.mp hd hx]
    · simp [hx]

/-- Only strictly ordered rational endpoints are needed for the samples. -/
theorem samples_tendsto_of_qbox {z : ℕ × ℕ → Fin d → ℝ} {θ : Fin d → ℝ}
    (hbox : ∀ l u : Fin d → ℚ, (∀ i, l i < u i) →
      Tendsto (samples z θ (qbox l u)) atTop (𝓝 (boxVol l u)))
    {B : Set (Fin d → ℝ)} (hB : Bornology.IsBounded B)
    (hfrontier : volume (frontier B) = 0) :
    Tendsto (samples z θ B) atTop (𝓝 (volume.real B)) := by
  refine tendsto_of_qbox (samples_boundedContent z θ) ?_ hB hfrontier
  intro l u
  by_cases h : ∀ i, l i < u i
  · rw [volume_real_qbox h]
    exact hbox l u h
  · have he : qbox l u = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h fun i => by exact_mod_cast (hx i).1.trans (hx i).2
    simp [he, samples]

end PPC
