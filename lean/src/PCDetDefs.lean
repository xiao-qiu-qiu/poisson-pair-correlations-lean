import PCDefs

/-! Weight for the overlap of two near-diagonal strips. -/

namespace PPC
noncomputable section

def detAbs (p q : ℕ × ℕ) : ℤ :=
  |(q.1 : ℤ) * p.2 - (p.1 : ℤ) * q.2|

/-- Count parallel pairs at full weight. -/
def detWeight (p q : ℕ × ℕ) : ℝ :=
  if detAbs p q = 0 then 1 else
    min 1 ((height ((p.2 : ℚ) / q.2) : ℝ)⁻¹ +
      ((p.2 : ℝ) + q.2) * Nat.gcd p.1 q.1 / (detAbs p q : ℝ))

theorem detWeight_nonneg (p q : ℕ × ℕ) : 0 ≤ detWeight p q := by
  unfold detWeight detAbs
  split <;> positivity

theorem detWeight_le_one (p q : ℕ × ℕ) : detWeight p q ≤ 1 := by
  unfold detWeight
  split
  · exact le_rfl
  · exact min_le_left _ _

end
end PPC
