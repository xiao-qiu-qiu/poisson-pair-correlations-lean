import PCVariance
import PCTwin

/-! Primitive labels on disjoint geometric scales. -/

open Finset MeasureTheory

namespace PPC.Shell
noncomputable section

def R (j : ℕ) : ℕ := 16 ^ j

def S (j : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (R j) (16 * R j) ×ˢ Ioc (R j) (16 * R j)).filter fun p =>
    Nat.Coprime p.1 p.2

def A (ρ σ : ℝ) (j : ℕ) (p : ℕ × ℕ) : Set (Torus 2) :=
  twin p.1 p.2 (ρ / (R j : ℝ) ^ 2) (σ / j)

def m (ρ σ : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ S j, volume.real (A ρ σ j p)

theorem A_measurable (ρ σ : ℝ) (j : ℕ) (p : ℕ × ℕ) :
    MeasurableSet (A ρ σ j p) := twin_measurable _ _ _ _

theorem R_pos (j : ℕ) : 0 < R j := by unfold R; positivity

theorem R_mono : Monotone R :=
  fun _ _ h => Nat.pow_le_pow_right (by decide : 0 < 16) h

theorem mem_S {j : ℕ} {p : ℕ × ℕ} :
    p ∈ S j ↔ (R j < p.1 ∧ p.1 ≤ 16 * R j) ∧
      (R j < p.2 ∧ p.2 ≤ 16 * R j) ∧ Nat.Coprime p.1 p.2 := by
  simp only [S, mem_filter, mem_product, mem_Ioc, and_assoc]

end
end PPC.Shell
