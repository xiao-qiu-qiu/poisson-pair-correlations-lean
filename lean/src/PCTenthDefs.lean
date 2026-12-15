import PCOddDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace PPC

noncomputable def good (c : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => (oddOmega n : ℝ) ≤ c * Real.log (1 + Real.log X)

end PPC
