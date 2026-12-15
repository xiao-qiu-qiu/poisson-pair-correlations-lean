import Mathlib.Data.Nat.Factorization.Basic

/-! The number of odd prime factors counted with multiplicity. -/

open Finset
namespace PPC

def oddOmega (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors.erase 2, n.factorization p

@[simp] theorem oddOmega_one : oddOmega 1 = 0 := by simp [oddOmega]

private lemma oddOmega_sum {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    oddOmega m = ∑ p ∈ n.primeFactors.erase 2, m.factorization p := by
  refine sum_subset (erase_subset_erase _ (Nat.primeFactors_mono hmn hn)) ?_
  intro p hp hm
  by_contra h
  exact hm (mem_erase.mpr ⟨(mem_erase.mp hp).1, by
    simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h⟩)

theorem oddOmega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    oddOmega (m * n) = oddOmega m + oddOmega n := by
  rw [oddOmega_sum (dvd_mul_right m n) (mul_ne_zero hm hn),
    oddOmega_sum (dvd_mul_left n m) (mul_ne_zero hm hn), ← sum_add_distrib]
  simp only [oddOmega, Nat.factorization_mul hm hn, Finsupp.add_apply]

theorem oddOmega_prime {p : ℕ} (hp : p.Prime) :
    oddOmega p = if p = 2 then 0 else 1 := by
  rw [oddOmega, hp.primeFactors]
  by_cases h : p = 2
  · subst p
    simp
  · rw [erase_eq_of_notMem (by simpa using Ne.symm h), sum_singleton,
      hp.factorization_self, ite_eq_right h]

end PPC
