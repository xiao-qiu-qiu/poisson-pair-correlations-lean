import PCDefs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Int.Interval

open Finset
namespace PPC

noncomputable def trigEval (D : ℕ) (c : ℤ → ℂ) (t : Circle) : ℝ :=
  (∑ h ∈ Icc (-(D : ℤ)) (D : ℤ), c h * fourier h t).re

end PPC
