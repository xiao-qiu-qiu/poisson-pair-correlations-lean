import PCSteinDefs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Exact scalar Steinhaus moments on a finite character space. -/

open Finset

namespace PPC.Stein
noncomputable section

variable {ι κ : Type*} {P : ℕ}

private def poly (s : Finset ι) (v : ι → ℕ) (χ : DirichletCharacter ℂ P) : ℂ :=
  ∑ p ∈ s, χ (v p)

private lemma orthogonal [Fact P.Prime] {a b : ℕ} (ha : 0 < a) (haP : a < P) (hbP : b < P) :
    (∑ χ : DirichletCharacter ℂ P, star (χ a) * χ b) =
      (P.totient : ℂ) * Complex.ofReal (if a = b then 1 else 0) := by
  have hu : IsUnit (a : ZMod P) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => haP.not_ge (Nat.le_of_dvd ha hd)
  have heq : (a : ZMod P) = b ↔ a = b := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt haP, Nat.mod_eq_of_lt hbP]
  simp only [MulChar.star_apply', MulChar.inv_apply']
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases h : a = b <;> simp [heq, h]

private lemma norm_expand (s : Finset ι) (v : ι → ℕ) (χ : DirichletCharacter ℂ P) :
    ((‖poly s v χ‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ s, ∑ q ∈ s, star (χ (v p)) * χ (v q) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', poly, map_sum, sum_mul]
  simp only [mul_sum, Complex.star_def]

private lemma second_moment [Fact P.Prime] (s : Finset ι) (v : ι → ℕ)
    (hv : ∀ p ∈ s, 0 < v p ∧ v p < P) :
    (∑ χ : DirichletCharacter ℂ P, ‖poly s v χ‖ ^ 2) = (P.totient : ℝ) * R2 s v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, R2]
  simp only [norm_expand, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  exact orthogonal (hv p hp).1 (hv p hp).2 (hv q hq).2

private lemma poly_product (s : Finset ι) (v : ι → ℕ) (t : Finset κ) (w : κ → ℕ)
    (χ : DirichletCharacter ℂ P) :
    poly (s ×ˢ t) (fun x => v x.1 * w x.2) χ = poly s v χ * poly t w χ := by
  rw [poly, poly, poly, sum_product, sum_mul]
  simp only [Nat.cast_mul, map_mul, mul_sum]

private lemma poly_fifth (F : Finset ℕ) (χ : DirichletCharacter ℂ P) :
    poly (Fintype.piFinset (fun _ : Fin 5 => F)) (fun x => ∏ i, x i) χ =
      poly F id χ ^ 5 := by
  unfold poly
  rw [sum_pow']
  simp only [Nat.cast_prod, map_prod, id_eq]

/-- Integer-power form of the interpolation with weights `3/5, 1/5, 1/5`.
For `T k = ∑ a b^k`, use the midpoints 1, 2 and 3 and bound `T 5` separately. -/
private lemma interpolate (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i ^ 2) ^ 5 ≤
      (∑ i ∈ s, a i) ^ 3 * (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 10) := by
  let T (k : ℕ) := ∑ i ∈ s, a i * b i ^ k
  have hT (k : ℕ) : 0 ≤ T k :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (pow_nonneg (hb i) k)
  have hmid (i j k : ℕ) (he : 2 * k = i + j) : T k ^ 2 ≤ T i * T j := by
    unfold T
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun x _ => mul_nonneg (ha x) (pow_nonneg (hb x) i))
      (fun x _ => mul_nonneg (ha x) (pow_nonneg (hb x) j)) ?_
    intro x _
    rw [mul_pow, ← pow_mul, mul_comm k, he, pow_add]
    exact le_of_eq (by ring)
  have h5 : T 5 ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 10) := by
    unfold T
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => sq_nonneg _)
      (fun i _ => by positivity) (fun i _ => le_of_eq (by ring))
  have h4 : T 2 ^ 4 ≤ T 1 ^ 3 * T 5 := by
    calc
      _ = (T 2 ^ 2) ^ 2 := by ring
      _ ≤ (T 1 * T 3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hmid 1 3 2 rfl) 2
      _ = T 1 ^ 2 * T 3 ^ 2 := mul_pow _ _ _
      _ ≤ T 1 ^ 2 * (T 1 * T 5) :=
        mul_le_mul_of_nonneg_left (hmid 1 5 3 rfl) (sq_nonneg _)
      _ = _ := by ring
  change T 2 ^ 5 ≤ _
  have h0 : T 0 = ∑ i ∈ s, a i := by simp [T]
  rw [← h0]
  rcases (hT 2).eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 5 ≠ 0)]
    have := hT 0
    positivity
  apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
  calc
    _ = (T 2 ^ 4) ^ 2 := by ring
    _ ≤ (T 1 ^ 3 * T 5) ^ 2 := pow_le_pow_left₀ (pow_nonneg (hT 2) 4) h4 2
    _ = (T 1 ^ 2) ^ 3 * T 5 ^ 2 := by ring
    _ ≤ (T 0 * T 2) ^ 3 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 10)) :=
      mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hmid 0 2 1 rfl) 3) h5
        (sq_nonneg _) (pow_nonneg (mul_nonneg (hT 0) (hT 2)) 3)
    _ = _ := by ring

private lemma fourth_moment [Fact P.Prime] (s : Finset ι) (v : ι → ℕ)
    (hv : ∀ x ∈ s ×ˢ s, 0 < v x.1 * v x.2 ∧ v x.1 * v x.2 < P) :
    (∑ χ : DirichletCharacter ℂ P, (‖poly s v χ‖ ^ 2) ^ 2) =
      (P.totient : ℝ) * R4 s v := by
  have h := second_moment (s ×ˢ s) (fun x => v x.1 * v x.2) hv
  simp only [poly_product, ← sq, norm_pow, R2, sum_product] at h
  exact h

private lemma tenth_moment [Fact P.Prime] (F : Finset ℕ)
    (hF : ∀ x ∈ Fintype.piFinset (fun _ : Fin 5 => F), 0 < ∏ i, x i ∧ (∏ i, x i) < P) :
    (∑ χ : DirichletCharacter ℂ P, ‖poly F id χ‖ ^ 10) =
      (P.totient : ℝ) * F10 F := by
  have h := second_moment (Fintype.piFinset (fun _ : Fin 5 => F)) (fun x => ∏ i, x i) hF
  simp only [poly_fifth, norm_pow, ← pow_mul] at h
  exact h

private lemma mixed_moment [Fact P.Prime] (s : Finset ι) (v : ι → ℕ) (F : Finset ℕ)
    (hvF : ∀ x ∈ s ×ˢ F, 0 < v x.1 * x.2 ∧ v x.1 * x.2 < P) :
    (∑ χ : DirichletCharacter ℂ P, ‖poly s v χ‖ ^ 2 * ‖poly F id χ‖ ^ 2) =
      (P.totient : ℝ) * M s v F := by
  have h := second_moment (s ×ˢ F) (fun x => v x.1 * id x.2) hvF
  simp only [poly_product, norm_mul, mul_pow] at h
  refine h.trans (congrArg ((P.totient : ℝ) * ·) ?_)
  simp only [R2, sum_product, id_eq, M]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Exact multiplicative interpolation. Repeated values of `v` keep their
ordered multiplicities throughout the character sums. -/
theorem M_pow_five_le (s : Finset ι) (v : ι → ℕ) (F : Finset ℕ)
    (hv : ∀ p ∈ s, 0 < v p) (hF : ∀ h ∈ F, 0 < h) :
    M s v F ^ 5 ≤ R2 s v ^ 3 * R4 s v * F10 F := by
  let T := Fintype.piFinset (fun _ : Fin 5 => F)
  let B₂ := s.sup v
  let B₄ := (s ×ˢ s).sup (fun x => v x.1 * v x.2)
  let B₁₀ := T.sup (fun x => ∏ i, x i)
  let Bm := (s ×ˢ F).sup (fun x => v x.1 * x.2)
  obtain ⟨P, hP, hprime⟩ := Nat.exists_infinite_primes (B₂ + B₄ + B₁₀ + Bm + 1)
  let : Fact P.Prime := ⟨hprime⟩
  have h₂ : ∀ x ∈ s, 0 < v x ∧ v x < P := fun x hx =>
    ⟨hv x hx, lt_of_le_of_lt (show v x ≤ B₂ from le_sup (f := v) hx) (by omega)⟩
  have h₄ : ∀ x ∈ s ×ˢ s, 0 < v x.1 * v x.2 ∧ v x.1 * v x.2 < P := by
    intro x hx
    have hb : v x.1 * v x.2 ≤ B₄ := le_sup (f := fun y => v y.1 * v y.2) hx
    obtain ⟨hp, hq⟩ := mem_product.mp hx
    exact ⟨Nat.mul_pos (hv _ hp) (hv _ hq), by omega⟩
  have h₁₀ : ∀ x ∈ T, 0 < ∏ i, x i ∧ (∏ i, x i) < P := by
    intro x hx
    have hb : (∏ i, x i) ≤ B₁₀ := le_sup (f := fun y => ∏ i, y i) hx
    exact ⟨prod_pos fun i _ => hF _ (Fintype.mem_piFinset.mp hx i), by omega⟩
  have hm : ∀ x ∈ s ×ˢ F, 0 < v x.1 * x.2 ∧ v x.1 * x.2 < P := by
    intro x hx
    have hb : v x.1 * x.2 ≤ Bm := le_sup (f := fun y => v y.1 * y.2) hx
    obtain ⟨hp, hh⟩ := mem_product.mp hx
    exact ⟨Nat.mul_pos (hv _ hp) (hF _ hh), by omega⟩
  have h := interpolate (univ : Finset (DirichletCharacter ℂ P))
    (fun χ => ‖poly s v χ‖ ^ 2) (fun χ => ‖poly F id χ‖)
    (fun _ => sq_nonneg _) (fun _ => norm_nonneg _)
  rw [mixed_moment s v F hm, second_moment s v h₂, fourth_moment s v h₄,
    tenth_moment F h₁₀] at h
  have ht : 0 < (P.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hprime.pos
  apply (mul_le_mul_iff_right₀ (pow_pos ht 5)).mp
  rw [← mul_pow]
  exact h.trans_eq (by ring)

end
end PPC.Stein
