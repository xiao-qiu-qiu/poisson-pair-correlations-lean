import PCDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand

/-! An increasing sequence of order `n log n` with additive energy `O(N³ / log N)`. -/

open Finset Filter

namespace PPC
namespace Endpoint

noncomputable section

abbrev Pair := ℕ × ℕ

variable (a : ℕ → ℤ)

def diff (x : Pair) : ℤ := a x.1 - a x.2

def collisions (P Q : Finset Pair) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ Q, if diff a x = diff a y then (1 : ℝ) else 0

def blockEnergy (S : Finset ℕ) : ℝ := collisions a (S ×ˢ S) (S ×ˢ S)

private def freq (P : Finset Pair) (z : ℤ) : ℝ :=
  ∑ x ∈ P, if diff a x = z then (1 : ℝ) else 0

private lemma collisions_eq (P Q : Finset Pair) (D : Finset ℤ)
    (hP : ∀ x ∈ P, diff a x ∈ D) :
    collisions a P Q = ∑ z ∈ D, freq a P z * freq a Q z := by
  unfold collisions freq
  simp_rw [sum_mul]
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun x hx => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left (hP x hx)]
  simp only [eq_comm (a := diff a x)]

private lemma mixed_le (P Q : Finset Pair) :
    2 * collisions a P Q ≤ collisions a P P + collisions a Q Q := by
  let D := P.image (diff a) ∪ Q.image (diff a)
  have hP : ∀ x ∈ P, diff a x ∈ D := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hQ : ∀ y ∈ Q, diff a y ∈ D := fun y hy => mem_union_right _ (mem_image_of_mem _ hy)
  rw [collisions_eq a P Q D hP, collisions_eq a P P D hP, collisions_eq a Q Q D hQ,
    mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith only [sq_nonneg (freq a P z - freq a Q z)]

private lemma union_le (P Q : Finset Pair) :
    collisions a (P ∪ Q) (P ∪ Q) ≤ 2 * (collisions a P P + collisions a Q Q) := by
  have h : collisions a (P ∪ Q) (P ∪ Q) ≤
      collisions a P P + collisions a P Q + (collisions a Q P + collisions a Q Q) := by
    have hu (f : Pair → ℝ) (hf : ∀ x, 0 ≤ f x) :
        ∑ x ∈ P ∪ Q, f x ≤ ∑ x ∈ P, f x + ∑ x ∈ Q, f x := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)
    unfold collisions
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine (hu _ (fun _ => sum_nonneg fun _ _ => by split <;> norm_num)).trans ?_
    apply add_le_add <;> apply sum_le_sum <;> intro x _
    all_goals exact hu _ (fun _ => by split <;> norm_num)
  linarith only [h, mixed_le a P Q, mixed_le a Q P]

private lemma cross (S T : Finset ℕ) :
    collisions a (S ×ˢ T) (S ×ˢ T) = collisions a (S ×ˢ S) (T ×ˢ T) := by
  simp only [collisions, sum_product, diff]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  exact if_congr sub_eq_sub_iff_sub_eq_sub rfl rfl

/-- Cross differences are controlled by the two within-set energies. -/
lemma blockEnergy_union (S T : Finset ℕ) :
    blockEnergy a (S ∪ T) ≤ 8 * (blockEnergy a S + blockEnergy a T) := by
  unfold blockEnergy
  rw [union_product, product_union, product_union]
  refine (union_le a _ _).trans ?_
  have hS := union_le a (S ×ˢ S) (S ×ˢ T)
  have hT := union_le a (T ×ˢ S) (T ×ˢ T)
  rw [cross a S T] at hS
  rw [cross a T S] at hT
  linarith only [hS, hT, mixed_le a (S ×ˢ S) (T ×ˢ T), mixed_le a (T ×ˢ T) (S ×ˢ S)]

lemma blockEnergy_mono {S T : Finset ℕ} (h : S ⊆ T) :
    blockEnergy a S ≤ blockEnergy a T := by
  have hs : S ×ˢ S ⊆ T ×ˢ T := product_subset_product h h
  unfold blockEnergy collisions
  refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hs ?_).trans
    (sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro y _ _
    split <;> norm_num
  · exact fun x _ _ => sum_nonneg fun y _ => by split <;> norm_num

end

private theorem prime_exists (j : ℕ) : ∃ p, Nat.Prime p ∧ 2 * (j + 1) < p := by
  obtain ⟨p, hp, hl, _⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (j + 1)) (by omega)
  exact ⟨p, hp, hl⟩

def prime (j : ℕ) : ℕ := Nat.find (prime_exists j)

lemma prime_spec (j : ℕ) : Nat.Prime (prime j) ∧ 2 * (j + 1) < prime j :=
  Nat.find_spec (prime_exists j)

lemma prime_le (j : ℕ) : prime j ≤ 4 * (j + 1) := by
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (j + 1)) (by omega)
  exact (Nat.find_min' (prime_exists j) (m := p) ⟨hp, hl⟩).trans (by omega)

lemma prime_mono : Monotone prime := by
  intro i j hij
  obtain ⟨hp, hl⟩ := prime_spec j
  exact Nat.find_min' (prime_exists i) ⟨hp, by omega⟩

def code (p n : ℕ) : ℕ := 2 * p * n + n ^ 2 % p + 1

/-- A single global index works across block boundaries since the primes are nondecreasing. -/
def u (n : ℕ) : ℕ := code (prime (Nat.log 4 n)) n

lemma u_pos (n : ℕ) : 0 < u n := Nat.succ_pos _

lemma u_strictMono : StrictMono u := by
  intro m n hmn
  have hp := (prime_spec (Nat.log 4 m)).1.pos
  have hres := Nat.mod_lt (m ^ 2) hp
  have hmul : 2 * prime (Nat.log 4 m) * (m + 1) ≤ 2 * prime (Nat.log 4 n) * n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (prime_mono (Nat.log_mono_right hmn.le))) hmn
  rw [Nat.mul_add, Nat.mul_one] at hmul
  unfold u code
  omega

private lemma high_digit {p : ℕ} (hp : 0 < p) (i l : ℕ) :
    (2 * p * i + i ^ 2 % p + (2 * p * l + l ^ 2 % p)) / (2 * p) = i + l := by
  have h : i ^ 2 % p + l ^ 2 % p < 2 * p := by
    have := Nat.mod_lt (i ^ 2) hp
    have := Nat.mod_lt (l ^ 2) hp
    omega
  rw [add_add_add_comm, ← Nat.mul_add, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h, add_zero]

/-- The two low digits have sum below the radix. Equality of the high digits
then turns the quadratic congruence into a product of two linear factors. -/
private lemma decode {p i l k j : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (h : code p i + code p l = code p k + code p j) :
    i + l = k + j ∧ (k % p = i % p ∨ k % p = l % p) := by
  have h' : 2 * p * i + i ^ 2 % p + (2 * p * l + l ^ 2 % p) =
      2 * p * k + k ^ 2 % p + (2 * p * j + j ^ 2 % p) := by
    unfold code at h
    omega
  have hs : i + l = k + j := by
    rw [← high_digit hp.pos i l, ← high_digit hp.pos k j, h']
  refine ⟨hs, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdiv => hp2.not_ge (Nat.le_of_dvd (by decide) hdiv)
  have hs' : (i : ZMod p) + l = k + j := by rw [← Nat.cast_add, ← Nat.cast_add, hs]
  have hsq := congrArg (fun n : ℕ => (n : ZMod p)) h'
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul,
    zero_add, ZMod.natCast_mod, Nat.cast_pow] at hsq
  have hprod : (2 : ZMod p) * ((k - (i : ZMod p)) * (k - (l : ZMod p))) = 0 := by
    linear_combination (i + l - k + (j : ZMod p)) * hs' - hsq
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff']
  simpa only [mul_eq_zero, sub_eq_zero] using (mul_eq_zero.mp hprod).resolve_left h2

def seqZ (n : ℕ) : ℤ := u n

private def reps (S : Finset ℕ) (i l : ℕ) : Finset Pair :=
  (S ×ˢ S).filter fun x => seqZ i - seqZ x.1 = seqZ x.2 - seqZ l

private lemma energy_eq_sum_reps (S : Finset ℕ) :
    blockEnergy seqZ S = ∑ i ∈ S, ∑ l ∈ S, ((reps S i l).card : ℝ) := by
  simp only [blockEnergy, collisions, sum_product]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_product']
  exact sum_boole (fun x : Pair => diff seqZ (i, x.1) = diff seqZ (x.2, l)) (S ×ˢ S)

/-- For fixed `i,l`, the first unknown has at most two residues and determines the second. -/
private lemma reps_le {S : Finset ℕ} {p M : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hS : ∀ n ∈ S, n ≤ M) (hc : ∀ n ∈ S, u n = code p n)
    {i l : ℕ} (hi : i ∈ S) (hl : l ∈ S) :
    (reps S i l).card ≤ (M / p + 1) * 2 := by
  have hdecode : ∀ x ∈ reps S i l, x.1 ≤ M ∧ i + l = x.1 + x.2 ∧
      (x.1 % p = i % p ∨ x.1 % p = l % p) := by
    rintro ⟨k, j⟩ hx
    unfold reps at hx
    obtain ⟨hmem, heq⟩ := mem_filter.mp hx
    obtain ⟨hk, hj⟩ := mem_product.mp hmem
    change (u i : ℤ) - u k = (u j : ℤ) - u l at heq
    refine ⟨hS k hk, decode hp hp2 ?_⟩
    rw [hc i hi, hc l hl, hc k hk, hc j hj] at heq
    change code p i + code p l = code p k + code p j
    omega
  calc
    _ ≤ #(range (M / p + 1) ×ˢ ({i % p, l % p} : Finset ℕ)) := by
      apply card_le_card_of_injOn (fun x => (x.1 / p, x.1 % p))
      · intro x hx
        obtain ⟨hM, _, hres⟩ := hdecode x hx
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hM)),
          mem_insert.mpr (hres.imp_right mem_singleton.mpr)⟩
      · rintro ⟨k, j⟩ hx ⟨k', j'⟩ hy hxy
        obtain ⟨hq, hr⟩ := Prod.mk.inj hxy
        have hk : k = k' := by
          calc
            k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
            _ = k' % p + p * (k' / p) := by rw [show k % p = k' % p from hr,
              show k / p = k' / p from hq]
            _ = k' := Nat.mod_add_div k' p
        have hs : k + j = k' + j' := (hdecode _ hx).2.1.symm.trans (hdecode _ hy).2.1
        exact Prod.ext hk (show j = j' by omega)
    _ ≤ _ := by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ (by simpa using card_insert_le (i % p) {l % p})

lemma block_bound (j : ℕ) :
    ((j : ℝ) + 1) * blockEnergy seqZ (Ico (4 ^ j) (4 ^ (j + 1))) ≤
      4 * ((4 : ℝ) ^ (j + 1)) ^ 3 := by
  let M := 4 ^ (j + 1)
  let S : Finset ℕ := Ico (4 ^ j) M
  have hS : ∀ n ∈ S, n ≤ M := fun n hn => (mem_Ico.mp hn).2.le
  have hc : ∀ n ∈ S, u n = code (prime j) n := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    unfold u
    rw [Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]
  have hcard : S.card ≤ M := by simp [S, Nat.card_Ico]
  obtain ⟨hp, hp'⟩ := prime_spec j
  have hq : M / prime j * (j + 1) ≤ M :=
    (Nat.mul_le_mul_left _ (show j + 1 ≤ prime j by omega)).trans (Nat.div_mul_le_self _ _)
  have hj : j + 1 ≤ M := (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hcount : ∀ i ∈ S, ∀ l ∈ S, (j + 1) * (reps S i l).card ≤ 4 * M := by
    intro i hi l hl
    refine (Nat.mul_le_mul_left _ (reps_le hp (by omega) hS hc hi hl)).trans ?_
    nlinarith only [hq, hj]
  change ((j : ℝ) + 1) * blockEnergy seqZ S ≤ _
  rw [energy_eq_sum_reps, mul_sum]
  calc
    _ ≤ ∑ _i ∈ S, ∑ _l ∈ S, (4 : ℝ) * M := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      exact sum_le_sum fun l hl => by exact_mod_cast hcount i hi l hl
    _ = (S.card : ℝ) * (S.card * (4 * M : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ) * (M * (4 * M : ℝ)) := by gcongr
    _ = _ := by
      unfold M
      push_cast
      ring

lemma blockEnergy_nonneg (S : Finset ℕ) : 0 ≤ blockEnergy seqZ S := by
  rw [energy_eq_sum_reps]
  positivity

/-- The factor eight in the union bound is absorbed by the cubic growth `4³`. -/
lemma prefix_bound (j : ℕ) :
    ((j : ℝ) + 1) * blockEnergy seqZ (Ico 1 (4 ^ j)) ≤
      128 * ((4 : ℝ) ^ j) ^ 3 := by
  induction j with
  | zero => simp [blockEnergy, collisions]
  | succ j ih =>
    have h₁ : 1 ≤ (4 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have h₂ : (4 : ℕ) ^ j ≤ 4 ^ (j + 1) := by rw [pow_succ]; omega
    rw [← Ico_union_Ico_eq_Ico h₁ h₂, Nat.cast_succ]
    let S : Finset ℕ := Ico 1 (4 ^ j)
    let T : Finset ℕ := Ico (4 ^ j) (4 ^ (j + 1))
    calc
      _ ≤ (2 * ((j : ℝ) + 1)) * (8 * (blockEnergy seqZ S + blockEnergy seqZ T)) := by
        apply mul_le_mul (by linarith) (blockEnergy_union seqZ S T)
          (blockEnergy_nonneg _) (by positivity)
      _ = 16 * (((j : ℝ) + 1) * blockEnergy seqZ S +
            ((j : ℝ) + 1) * blockEnergy seqZ T) := by ring
      _ ≤ 16 * (128 * ((4 : ℝ) ^ j) ^ 3 + 4 * ((4 : ℝ) ^ (j + 1)) ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add ih (block_bound j)) (by norm_num)
      _ ≤ _ := by
        rw [pow_succ (4 : ℝ) j]
        nlinarith only [show 0 ≤ ((4 : ℝ) ^ j) ^ 3 by positivity]

lemma energy_le {N : ℕ} (hN : 1 < N) :
    energy seqZ N ≤ (8192 * Real.log 4) * (N : ℝ) ^ 3 / Real.log N := by
  let j := Nat.log 4 N + 1
  have h₁ : N < 4 ^ j := Nat.lt_pow_succ_log_self (by decide) N
  have h₂ : (4 : ℝ) ^ j ≤ 4 * N := by
    unfold j
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0))
      (by norm_num)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog' : Real.log N ≤ Real.log 4 * ((j : ℝ) + 1) := by
    have h := Real.log_le_log (show 0 < (N : ℝ) by positivity)
      (show (N : ℝ) ≤ 4 ^ j by exact_mod_cast h₁.le)
    rw [Real.log_pow] at h
    linarith only [h, h4]
  have hsub : Icc 1 N ⊆ Ico 1 (4 ^ j) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    exact mem_Ico.mpr ⟨hl, hu.trans_lt h₁⟩
  rw [le_div_iff₀ hlog]
  change blockEnergy seqZ (Icc 1 N) * Real.log N ≤ _
  calc
    _ ≤ blockEnergy seqZ (Ico 1 (4 ^ j)) * (Real.log 4 * ((j : ℝ) + 1)) :=
      mul_le_mul (blockEnergy_mono seqZ hsub) hlog' hlog.le (blockEnergy_nonneg _)
    _ = Real.log 4 * (((j : ℝ) + 1) * blockEnergy seqZ (Ico 1 (4 ^ j))) := by ring
    _ ≤ Real.log 4 * (128 * ((4 : ℝ) ^ j) ^ 3) :=
      mul_le_mul_of_nonneg_left (prefix_bound j) h4.le
    _ ≤ Real.log 4 * (128 * (4 * (N : ℝ)) ^ 3) := by gcongr
    _ = _ := by ring

lemma growth_le {n : ℕ} (hn : 4 ≤ n) :
    (u n : ℝ) ≤ (24 / Real.log 4) * n * Real.log n := by
  let j := Nat.log 4 n
  have hu : u n ≤ 12 * (j + 1) * n := by
    have hres := Nat.mod_lt (n ^ 2) (prime_spec j).1.pos
    have hp : prime j ≤ prime j * n := Nat.le_mul_of_pos_right _ (by omega)
    have hm := Nat.mul_le_mul_right n (prime_le j)
    change 2 * prime j * n + n ^ 2 % prime j + 1 ≤ _
    nlinarith only [hres, hp, hm]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₁ : Real.log 4 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h₂ : (j : ℝ) * Real.log 4 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by
      exact_mod_cast Nat.pow_log_le_self 4 (by omega : n ≠ 0))
  calc
    _ ≤ 12 * ((j : ℝ) + 1) * n := by exact_mod_cast hu
    _ = (12 / Real.log 4) * n * ((j + 1 : ℝ) * Real.log 4) := by field_simp
    _ ≤ (12 / Real.log 4) * n * (2 * Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₁, h₂]
    _ = _ := by ring

lemma energyBound : EnergyBound seqZ 1 := by
  refine ⟨8192 * Real.log 4, mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  rw [Real.rpow_one]
  exact energy_le hN

end Endpoint

/-- The explicit scalar sequence for the logarithmic endpoint. -/
theorem exists_endpoint_sequence :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, 0 < u n) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ K * n * Real.log n) ∧
      EnergyBound (fun n => (u n : ℤ)) 1 := by
  refine ⟨Endpoint.u, Endpoint.u_strictMono, Endpoint.u_pos,
    ⟨24 / Real.log 4, div_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩,
    Endpoint.energyBound⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  exact Endpoint.growth_le hn

end PPC
