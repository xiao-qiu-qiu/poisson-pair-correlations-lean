import PCTransition
import PCScalar

/-! Public entry points for sequences indexed by positive integers.
The unused value at zero is arbitrary, even for a bijection onto the integers. -/

open Filter Finset MeasureTheory Real

namespace PPC
noncomputable section
variable {d : ℕ} {a : ℕ → Fin d → ℤ}

private def doubled (a : ℕ → Fin d → ℤ) (n : ℕ) (i : Fin d) : ℤ :=
  if n = 0 then 1 else 2 * a n i

private theorem doubled_inj (ha : ∀ i, Set.InjOn (fun n => a n i) (Set.Ici 1)) :
    CoordInj (doubled a) := by
  intro i m n h
  change doubled a m i = doubled a n i at h
  unfold doubled at h
  split_ifs at h with hm hn hn
  · omega
  · omega
  · omega
  exact ha i (show 1 ≤ m by omega) (show 1 ≤ n by omega) (by dsimp; omega)

private theorem doubled_energy (a : ℕ → Fin d → ℤ) (N : ℕ) :
    energy (doubled a) N = energy a N := by
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  simp only [mem_Icc] at hp₁ hp₂ hq₁ hq₂
  apply if_congr _ rfl rfl
  simp only [funext_iff, Pi.sub_apply, doubled, ite_eq_right (by omega : p.1 ≠ 0),
    ite_eq_right (by omega : p.2 ≠ 0), ite_eq_right (by omega : q.1 ≠ 0),
    ite_eq_right (by omega : q.2 ≠ 0)]
  exact forall_congr' fun i => by omega

private theorem doubling_ae {P : Torus d → Prop}
    (h : ∀ᵐ α : Torus d, P ((2:ℤ) • α)) : ∀ᵐ α : Torus d, P α := by
  let f : Torus d → Torus d := fun α => (2:ℤ) • α
  have hf : Continuous f := by unfold f; fun_prop
  have hsur : Function.Surjective f := by
    intro y
    refine ⟨fun i => DivisibleBy.div (y i) (2:ℤ), funext fun i => ?_⟩
    exact DivisibleBy.div_cancel (y i) (by decide : (2:ℤ) ≠ 0)
  have hmp : MeasurePreserving f volume volume :=
    AddMonoidHom.measurePreserving (f := DistribSMul.toAddMonoidHom (Torus d) (2:ℤ))
      hf hsur rfl
  rw [ae_iff] at h ⊢
  let B := {α | ¬ P α}
  change volume (f ⁻¹' B) = 0 at h
  change volume B = 0
  by_contra hn
  obtain ⟨U,hU,ho,hu⟩ := (f ⁻¹' B).exists_isOpen_lt_of_lt (volume B)
    (h.trans_lt (pos_of_ne_zero hn))
  have hc : IsCompact (f '' Uᶜ) := ho.isClosed_compl.isCompact.image hf
  have hb : B ⊆ (f '' Uᶜ)ᶜ := by
    rintro _ hy ⟨x,hx,rfl⟩
    exact hx (hU hy)
  have hsub : f ⁻¹' (f '' Uᶜ)ᶜ ⊆ U := fun x hx => by
    by_contra hx'
    exact hx ⟨x,hx',rfl⟩
  exact hu.not_ge ((measure_mono hb).trans
    ((hmp.measure_preimage hc.measurableSet.compl.nullMeasurableSet).symm.trans_le
      (measure_mono hsub)))

private theorem transfer {b : ℕ → Torus d} {γ : Torus d} {θ : Fin d → ℝ}
    (h : ∀ᵐ α : Torus d, Poisson (points (doubled a) b α) γ θ) :
    ∀ᵐ α : Torus d, Poisson (points a b α) γ θ := by
  apply doubling_ae
  filter_upwards [h] with α hα
  intro B hb hf
  refine (hα B hb hf).congr' (Eventually.of_forall fun N => ?_)
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      points (doubled a) b α n = points a b ((2:ℤ) • α) n := by
    funext i
    have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    simp only [points, doubled, ite_eq_right hn', Pi.smul_apply, mul_comm (2:ℤ), mul_smul]
  unfold pairCount
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have he : liftDiff (points (doubled a) b α) γ p =
      liftDiff (points a b ((2:ℤ) • α)) γ p := by
    funext i
    unfold liftDiff
    rw [hpoint p.1 hp₁, hpoint p.2 hp₂]
  rw [he]

/-- Sharp sufficient logarithmic exponent for independent coordinate parameters. -/
theorem joint_positive (hd : 2 ≤ d)
    (ha : ∀ i, Set.InjOn (fun n => a n i) (Set.Ici 1))
    {C : ℝ} (hC : 1 < C) (he : EnergyBound a C)
    (b : ℕ → Torus d) (γ : Torus d) {θ : Fin d → ℝ} (hθ : Scaling θ) :
    ∀ᵐ α : Torus d, Poisson (points a b α) γ θ := by
  apply transfer
  exact joint_poisson hd (doubled_inj ha) hC
    (by simpa only [EnergyBound, doubled_energy] using he) b γ hθ

/-- Scalar sufficient exponent for sequences with arbitrary positive indices. -/
theorem scalar_positive {a : ℕ → Fin 1 → ℤ}
    (ha : ∀ i, Set.InjOn (fun n => a n i) (Set.Ici 1))
    {C : ℝ} (hC : 5 * exp 1 * log 5 / 3 - 1 < C) (he : EnergyBound a C)
    (b : ℕ → Torus 1) (γ : Torus 1) {θ : Fin 1 → ℝ} (hθ : Scaling θ) :
    ∀ᵐ α : Torus 1, Poisson (points a b α) γ θ := by
  apply transfer
  exact scalar_poisson (doubled_inj ha) hC
    (by simpa only [EnergyBound, doubled_energy] using he) b γ hθ

end
end PPC
