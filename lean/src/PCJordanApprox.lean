import PCJordanDefs
import Mathlib.MeasureTheory.Measure.Regular

/-! Finite unions of rational boxes and inner approximation of bounded open sets. -/

open MeasureTheory Filter Set
open scoped Topology

namespace PPC.Jordan

variable {d : ℕ} {F : ℕ → Set (Fin d → ℝ) → ℝ}

private theorem tendsto_union (hF : BoundedContent F) {A B : Set (Fin d → ℝ)}
    (ha : Bornology.IsBounded A) (hb : Bornology.IsBounded B) (hm : MeasurableSet A)
    (hA : Tendsto (fun N => F N A) atTop (𝓝 (volume.real A)))
    (hB : Tendsto (fun N => F N B) atTop (𝓝 (volume.real B)))
    (hAB : Tendsto (fun N => F N (A ∩ B)) atTop (𝓝 (volume.real (A ∩ B)))) :
    Tendsto (fun N => F N (A ∪ B)) atTop (𝓝 (volume.real (A ∪ B))) := by
  have hv := measureReal_union_add_inter' (μ := volume) (t := B) hm
    ha.measure_lt_top.ne hb.measure_lt_top.ne
  simp_rw [hF.union_eq _ ha hb, eq_sub_of_add_eq hv]
  exact (hA.add hB).sub hAB

/-- Intersecting all boxes in the induction hypothesis with a new box
preserves the number of indices, even when some intersections are empty. -/
theorem tendsto_finite_union (hF : BoundedContent F)
    (hbox : ∀ l u, Tendsto (fun N => F N (qbox l u)) atTop (𝓝 (volume.real (qbox l u))))
    {ι : Type*} (s : Finset ι) (l u : ι → Fin d → ℚ) :
    Tendsto (fun N => F N (⋃ j ∈ s, qbox (l j) (u j))) atTop
      (𝓝 (volume.real (⋃ j ∈ s, qbox (l j) (u j)))) := by
  classical
  induction s using Finset.induction_on generalizing l u with
  | empty => simp [hF.empty]
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine tendsto_union hF (isBounded_qbox _ _)
      ((Bornology.isBounded_biUnion_finset s).mpr (fun j _ => isBounded_qbox (l j) (u j)))
      (isOpen_qbox _ _).measurableSet (hbox _ _) (ih l u) ?_
    simp_rw [inter_iUnion₂, qbox_inter_qbox]
    exact ih (fun j i => max (l a i) (l j i)) (fun j i => min (u a i) (u j i))

private theorem exists_qbox_mem {U : Set (Fin d → ℝ)} (hU : IsOpen U) {x : Fin d → ℝ}
    (hx : x ∈ U) : ∃ l u, x ∈ qbox l u ∧ qbox l u ⊆ U := by
  obtain ⟨V, hV, hsub⟩ := isOpen_pi_iff'.mp hU x hx
  have hcoord (i : Fin d) : ∃ a b : ℚ,
      ((a : ℝ) < x i ∧ x i < (b : ℝ)) ∧ Ioo (a : ℝ) (b : ℝ) ⊆ V i := by
    obtain ⟨r, s, hrs, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hV i).1.mem_nhds (hV i).2)
    obtain ⟨a, hra, hax⟩ := exists_rat_btwn hrs.1
    obtain ⟨b, hxb, hbs⟩ := exists_rat_btwn hrs.2
    exact ⟨a, b, ⟨hax, hxb⟩, fun _ hy => h ⟨hra.trans hy.1, hy.2.trans hbs⟩⟩
  choose l u hlu hle using hcoord
  exact ⟨l, u, hlu, fun _ hy => hsub (fun i _ => hle i (hy i))⟩

theorem eventually_lt_open (hF : BoundedContent F)
    (hbox : ∀ l u, Tendsto (fun N => F N (qbox l u)) atTop (𝓝 (volume.real (qbox l u))))
    {U : Set (Fin d → ℝ)} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {a : ℝ} (ha : a < volume.real U) : ∀ᶠ N in atTop, a < F N U := by
  rcases lt_or_ge a 0 with hneg | hnonneg
  · exact Eventually.of_forall fun N => hneg.trans_le (hF.nonneg N U hb)
  have hlt : ENNReal.ofReal a < volume U :=
    (ENNReal.ofReal_lt_iff_lt_toReal hnonneg hb.measure_lt_top.ne).mpr ha
  obtain ⟨K, hKU, hK, hmass⟩ := ho.exists_lt_isCompact hlt
  choose l u hmem hsub using fun x : K => exists_qbox_mem ho (hKU x.property)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => qbox (l x) (u x))
    (fun _ => isOpen_qbox _ _) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  have hU : (⋃ j ∈ s, qbox (l j) (u j)) ⊆ U :=
    iUnion₂_subset fun j _ => hsub j
  have hreal : a < volume.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hnonneg hK.measure_lt_top.ne).mp hmass
  have hsvol := hreal.trans_le (measureReal_mono hs (hb.subset hU).measure_lt_top.ne)
  filter_upwards [(tendsto_finite_union hF hbox s l u).eventually_const_lt hsvol] with N hN
  exact hN.trans_le (hF.mono N _ _ hb hU)

end PPC.Jordan
