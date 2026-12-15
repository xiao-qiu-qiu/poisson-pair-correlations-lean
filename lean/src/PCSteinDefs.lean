import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Ordered multiplicative collision counts for the scalar interpolation step. -/

open Finset

namespace PPC.Stein
noncomputable section

variable {ι : Type*}

def R2 (s : Finset ι) (v : ι → ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, if v p = v q then (1 : ℝ) else 0

def R4 (s : Finset ι) (v : ι → ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, ∑ t ∈ s,
    if v p * v q = v r * v t then (1 : ℝ) else 0

def F10 (F : Finset ℕ) : ℝ :=
  ∑ h ∈ Fintype.piFinset (fun _ : Fin 5 => F),
    ∑ k ∈ Fintype.piFinset (fun _ : Fin 5 => F),
      if ∏ i, h i = ∏ i, k i then (1 : ℝ) else 0

def M (s : Finset ι) (v : ι → ℕ) (F : Finset ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, ∑ h ∈ F, ∑ k ∈ F,
    if v p * h = v q * k then (1 : ℝ) else 0

end
end PPC.Stein
