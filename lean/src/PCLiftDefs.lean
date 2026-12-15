import PCDefs

namespace PPC

noncomputable def rad {d : ℕ} (l u : Fin d → ℚ) (θ : Fin d → ℝ) (N : ℕ) (i : Fin d) : ℝ :=
  ((u i : ℝ) - (l i : ℝ)) / (2 * (N : ℝ) ^ θ i)

end PPC
