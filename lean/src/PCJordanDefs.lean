import PCWindow
import Mathlib.Tactic.Linarith

/-! Rational open boxes and finite additivity on bounded subsets of real space. -/

open MeasureTheory Set

namespace PPC

variable {d : ℕ}

structure BoundedContent (F : ℕ → Set (Fin d → ℝ) → ℝ) : Prop where
  empty : ∀ N, F N ∅ = 0
  nonneg : ∀ N A, Bornology.IsBounded A → 0 ≤ F N A
  mono : ∀ N A B, Bornology.IsBounded B → A ⊆ B → F N A ≤ F N B
  union : ∀ N A B, Bornology.IsBounded A → Bornology.IsBounded B →
    Disjoint A B → F N (A ∪ B) = F N A + F N B

theorem BoundedContent.union_eq {F : ℕ → Set (Fin d → ℝ) → ℝ} (hF : BoundedContent F)
    (N : ℕ) {A B : Set (Fin d → ℝ)} (ha : Bornology.IsBounded A)
    (hb : Bornology.IsBounded B) :
    F N (A ∪ B) = F N A + F N B - F N (A ∩ B) := by
  have hd := hF.union N (A ∩ B) (A \ B) (ha.subset inter_subset_left)
    (ha.subset sdiff_subset) (disjoint_sdiff_right.mono_left inter_subset_right)
  have hu := hF.union N B (A \ B) hb (ha.subset sdiff_subset) disjoint_sdiff_right
  rw [inter_union_sdiff] at hd
  rw [union_sdiff_self, union_comm] at hu
  linarith only [hd, hu]

theorem qbox_eq_pi (l u : Fin d → ℚ) :
    qbox l u = univ.pi (fun i => Ioo (l i : ℝ) (u i : ℝ)) := by
  ext x
  simp [qbox, mem_pi]

theorem isOpen_qbox (l u : Fin d → ℚ) : IsOpen (qbox l u) := by
  rw [qbox_eq_pi]
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

theorem isBounded_qbox (l u : Fin d → ℚ) : Bornology.IsBounded (qbox l u) := by
  rw [qbox_eq_pi]
  exact Bornology.isBounded_pi.mpr (.inr fun _ => Metric.isBounded_Ioo _ _)

theorem qbox_inter_qbox (l u l' u' : Fin d → ℚ) :
    qbox l u ∩ qbox l' u' = qbox (fun i => max (l i) (l' i)) (fun i => min (u i) (u' i)) := by
  ext x
  simp only [qbox, mem_inter_iff, mem_ofPred_eq, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨ha, hb⟩ i
    exact ⟨⟨(ha i).1, (hb i).1⟩, (ha i).2, (hb i).2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

theorem volume_real_qbox {l u : Fin d → ℚ} (h : ∀ i, l i < u i) :
    volume.real (qbox l u) = boxVol l u := by
  rw [qbox_eq_pi, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (by exact_mod_cast (h i).le)

end PPC
