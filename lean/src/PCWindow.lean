import PCDefs

/-! Window statistics. `z` is the unscaled, centred difference of a pair. -/

open MeasureTheory Filter Finset

namespace PPC
noncomputable section
open scoped Classical

variable {d : ℕ}

def qbox (l u : Fin d → ℚ) : Set (Fin d → ℝ) :=
  {x | ∀ i, (l i : ℝ) < x i ∧ x i < (u i : ℝ)}

def boxVol (l u : Fin d → ℚ) : ℝ := ∏ i, ((u i : ℝ) - (l i : ℝ))

def samples (z : ℕ × ℕ → Fin d → ℝ) (θ : Fin d → ℝ) (B : Set (Fin d → ℝ)) (N : ℕ) :
    ℝ := (1 / (N : ℝ)) * ∑ p ∈ pairs N,
      if (fun i => (N:ℝ) ^ θ i * z p i) ∈ B then (1 : ℝ) else 0

def liftDiff (x : ℕ → Torus d) (γ : Torus d) (p : ℕ × ℕ) (i : Fin d) : ℝ :=
  (AddCircle.equivIco (1:ℝ) (-1/2) (x p.1 i - x p.2 i - γ i)).val

def pairCount (x : ℕ → Torus d) (γ : Torus d) (θ : Fin d → ℝ)
    (B : Set (Fin d → ℝ)) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ p ∈ pairs N, ∑' k : Fin d → ℤ,
    if (fun i => (N:ℝ) ^ θ i * (liftDiff x γ p i + k i)) ∈ B then (1 : ℝ) else 0

def Poisson (x : ℕ → Torus d) (γ : Torus d) (θ : Fin d → ℝ) : Prop :=
  ∀ B : Set (Fin d → ℝ), Bornology.IsBounded B → volume (frontier B) = 0 →
    Tendsto (pairCount x γ θ B) atTop (nhds (volume.real B))

def cube (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ s}

def Diverges (x : ℕ → Torus d) (θ : Fin d → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ R : ℝ, ∃ᶠ N in atTop, R < pairCount x 0 θ (cube d s) N

end
end PPC
