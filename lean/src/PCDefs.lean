import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-! Basic conventions for joint pair correlations. Indices start at one. -/

open MeasureTheory Filter Finset

namespace PPC
noncomputable section

abbrev Circle := AddCircle (1 : ℝ)
abbrev Torus (d : ℕ) := Fin d → Circle

instance circleProbability : IsProbabilityMeasure (volume : Measure Circle) :=
  ⟨UnitAddCircle.measure_univ⟩

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 ≠ p.2)

def height (q : ℚ) : ℕ := max q.num.natAbs q.den

def cut (Y : ℕ) (q : ℚ) : ℝ :=
  if q ≠ 0 ∧ height q ≤ Y then (height q : ℝ)⁻¹ else 0

def energy {G : Type*} [Sub G] [DecidableEq G] (a : ℕ → G) (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N), ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N),
    if a p.1 - a p.2 = a q.1 - a q.2 then (1 : ℝ) else 0

def EnergyBound {G : Type*} [Sub G] [DecidableEq G] (a : ℕ → G) (C : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, energy a N ≤ K * (N : ℝ)^3 / Real.log N ^ C

variable {d : ℕ}

def CoordInj (a : ℕ → Fin d → ℤ) : Prop := ∀ i, Function.Injective fun n => a n i

def Scaling (θ : Fin d → ℝ) : Prop := (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1

def perturb (A : ℝ) (n : ℕ) : ℤ := ⌊Real.log n ^ A⌋

def near (v : ℕ → ℤ) (n : ℕ) : Fin 2 → ℤ := ![(n : ℤ), (n : ℤ) + v n]

def Slow (v : ℕ → ℤ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ n ∈ Ioc (N / 2) N,
    |(v n : ℝ) - (v N : ℝ)| ≤ K * Real.log N

def points (a : ℕ → Fin d → ℤ) (b : ℕ → Torus d) (α : Torus d) (n : ℕ) : Torus d :=
  fun i => a n i • α i + b n i

open scoped Classical in
def closeCount (x : ℕ → Torus d) (θ : Fin d → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ p ∈ pairs N,
    if ∀ i, dist (x p.1 i) (x p.2 i) < s / (N : ℝ) ^ θ i then (1 : ℝ) else 0

end
end PPC
