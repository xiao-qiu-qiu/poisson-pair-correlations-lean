import PCTenthDefs
import PCTenthFactor
import PCSteinDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Encode ordered multiplicative collisions by a dyadic table and a positive matrix. -/

open Finset Real
namespace PPC.Tenth
noncomputable section

abbrev Grid := Fin 5 → Fin 5 → ℕ
private abbrev Pair := (Fin 5 → ℕ) × (Fin 5 → ℕ)

def cell (u : ℕ) := Icc 1 (2 ^ (u + 1))

def matrices (u : Grid) : Finset Grid :=
  Fintype.piFinset fun i => Fintype.piFinset fun j => cell (u i j)

def weight (z : ℝ) (n : Grid) := ∏ i, ∏ j, z ^ oddOmega (n i j)

private def level (n : Grid) : Grid := fun i j => Nat.log 2 (n i j)

private def collisions (F : Finset ℕ) : Finset Pair :=
  let t := Fintype.piFinset fun _ : Fin 5 => F
  (t ×ˢ t).filter fun q => ∏ i, q.1 i = ∏ j, q.2 j

private lemma moment_eq (F : Finset ℕ) (W : ℝ) :
    Stein.F10 F * W = ∑ _q ∈ collisions F, W := by
  simp only [collisions, sum_filter, sum_product, Stein.F10, sum_mul, ite_mul, one_mul, zero_mul]

private lemma odd_prod (f : Fin 5 → ℕ) (hf : ∀ j, f j ≠ 0) (s : Finset (Fin 5)) :
    oddOmega (∏ j ∈ s, f j) = ∑ j ∈ s, oddOmega (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj,
      oddOmega_mul (hf j) (prod_ne_zero_iff.mpr fun k _ => hf k), ih]

private lemma level_bound (f : Fin 5 → ℕ) (hf : ∀ j, f j ≠ 0)
    {X : ℕ} (hX : ∏ j, f j ≤ X) :
    ∑ j, Nat.log 2 (f j) ≤ Nat.log 2 X := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod (fun j _ => Nat.pow_log_le_self 2 (hf j))).trans hX

private lemma row_weight {z c : ℝ} (hz : 0 < z) (hz' : z < 1)
    {X : ℕ} {n : Grid} (hr : ∀ i, (∏ j, n i j) ∈ good c X)
    (hn : ∀ i j, n i j ≠ 0) :
    (1 + log X) ^ (5 * c * log z) ≤ weight z n := by
  have hL : 0 < 1 + log X := add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)
  have hsum : ((∑ i, ∑ j, oddOmega (n i j) : ℕ) : ℝ) ≤
      5 * c * log (1 + log X) := by
    push_cast
    calc
      _ ≤ ∑ _i : Fin 5, c * log (1 + log X) := by
        refine sum_le_sum fun i _ => ?_
        have h := (mem_filter.mp (hr i)).2
        rw [odd_prod _ (hn i)] at h
        push_cast at h
        exact h
      _ = _ := by simp [mul_assoc]
  calc
    _ = z ^ (5 * c * log (1 + log X)) := by
      rw [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hz]
      congr 1
      ring
    _ ≤ z ^ ((∑ i, ∑ j, oddOmega (n i j) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hz hz'.le hsum
    _ = weight z n := by
      rw [Real.rpow_natCast]
      simp only [weight, prod_pow_eq_pow_sum]

private lemma represent {c : ℝ} {X : ℕ} {q : Pair} (hq : q ∈ collisions (good c X)) :
    ∃ n : Grid, (∀ i, ∏ j, n i j = q.1 i) ∧ (∀ j, ∏ i, n i j = q.2 j) ∧
      (∀ i j, n i j ≠ 0) := by
  obtain ⟨hm, he⟩ := mem_filter.mp hq
  have hh := Fintype.mem_piFinset.mp (mem_product.mp hm).1
  exact factor_matrix (fun i => Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (hh i)).1).1) he

/-- Choosing one refinement per collision is injective, since the two margins recover
the ordered tuple. Enlarging each cell to its full initial interval only adds mass. -/
theorem weighted_cover {c z : ℝ} (hz : 0 < z) (hz' : z < 1) (X : ℕ) :
    ∃ s : Finset Grid, (∀ u ∈ s, ∀ i, ∑ j, u i j ≤ Nat.log 2 X) ∧
      (∀ u ∈ s, ∀ j, ∑ i, u i j ≤ Nat.log 2 X) ∧
      Stein.F10 (good c X) * (1 + log X) ^ (5 * c * log z) ≤
        ∑ u ∈ s, ∑ n ∈ matrices u, weight z n := by
  let t := collisions (good c X)
  choose! n hr hc hn using fun q (hq : q ∈ t) => represent hq
  let s := t.image fun q => level (n q)
  have hrow (q : Pair) (hq : q ∈ t) (i : Fin 5) : (∏ j, n q i j) ∈ good c X := by
    rw [hr q hq i]
    exact Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hq).1).1 i
  refine ⟨s, ?_, ?_, ?_⟩
  · intro u hu i
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    exact level_bound _ (hn q hq i) (mem_Icc.mp (mem_filter.mp (hrow q hq i)).1).2
  · intro u hu j
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    apply level_bound (fun i => n q i j) (fun i => hn q hq i j)
    rw [hc q hq j]
    have hm := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hq).1).2 j
    exact (mem_Icc.mp (mem_filter.mp hm).1).2
  · rw [moment_eq]
    let enc : Pair → Σ _ : Grid, Grid := fun q => ⟨level (n q), n q⟩
    have hinj : Set.InjOn enc ↑t := by
      intro q hq q' hq' he
      have he' : n q = n q' := congrArg (fun x : Σ _ : Grid, Grid => x.2) he
      apply Prod.ext
      · exact funext fun i => by rw [← hr q hq i, ← hr q' hq' i, he']
      · exact funext fun j => by rw [← hc q hq j, ← hc q' hq' j, he']
    rw [sum_sigma' s matrices (fun _ => weight z)]
    apply sum_le_sum_of_injOn enc hinj
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
      refine mem_sigma.mpr ⟨mem_image_of_mem _ hq, Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mpr fun j => ?_⟩
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hn q hq i j),
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n q i j)).le⟩
    · exact fun q hq => row_weight hz hz' (hrow q hq) (hn q hq)
    · intro y _ _
      unfold weight
      exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

end
end PPC.Tenth
