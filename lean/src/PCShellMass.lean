import PCShellDefs
import PCDenseCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The primitive labels in a shell supply a harmonic lower bound for its mass. -/

open Finset MeasureTheory
namespace PPC.Shell

theorem card_lower (j : ℕ) : 32 * R j ^ 2 ≤ (S j).card := by
  let B := Icc 1 (16 * R j)
  let L := Icc 1 (R j)
  let C := (B ×ˢ B).filter fun p => Nat.Coprime p.1 p.2
  have hsub : C ⊆ S j ∪ (L ×ˢ B) ∪ (B ×ˢ L) := by
    intro p hp
    obtain ⟨hb, hc⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hb
    obtain ⟨h₁l, h₁u⟩ := mem_Icc.mp h₁
    obtain ⟨h₂l, h₂u⟩ := mem_Icc.mp h₂
    by_cases hx : p.1 ≤ R j
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨h₁l, hx⟩, h₂⟩))
    by_cases hy : p.2 ≤ R j
    · exact mem_union_right _ (mem_product.mpr ⟨h₁, mem_Icc.mpr ⟨h₂l, hy⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_S.mpr
      ⟨⟨lt_of_not_ge hx, h₁u⟩, ⟨lt_of_not_ge hy, h₂u⟩, hc⟩))
  have hc : 16 * R j * (16 * R j) ≤ 4 * C.card := four_mul_coprime_pairs_card _ _
  have hu := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hb : B.card = 16 * R j := by simp [B, Nat.card_Icc]
  have hl : L.card = R j := by simp [L, Nat.card_Icc]
  rw [card_product, card_product, hb, hl] at hu
  linarith only [hc, hu]

variable {ρ σ : ℝ} {j : ℕ}

theorem widths (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hσ : 0 < σ) (hσ2 : σ < 1 / 2)
    (hj : 1 ≤ j) :
    0 < ρ / (R j : ℝ)^2 ∧ ρ / (R j : ℝ)^2 < 1 / 2 ∧
    0 < σ / (j : ℝ) ∧ σ / (j : ℝ) < 1 / 2 := by
  have hr : (1 : ℝ) ≤ R j := by exact_mod_cast (show 1 ≤ R j from R_pos j)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨by positivity, (div_le_self hρ.le (one_le_pow₀ hr)).trans_lt hρ2,
    by positivity, (div_le_self hσ.le hj').trans_lt hσ2⟩

theorem mass_lower (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hσ : 0 < σ) (hσ2 : σ < 1 / 2)
    (hj : 1 ≤ j) : 128 * ρ * σ / j ≤ m ρ σ j := by
  obtain ⟨hr, hr2, hs, hs2⟩ := widths hρ hρ2 hσ hσ2 hj
  have hc : 32 * (R j : ℝ) ^ 2 ≤ (S j).card := by exact_mod_cast card_lower j
  have hrj := R_pos j
  calc
    _ = 32 * (R j : ℝ)^2 * (4 * (ρ / (R j : ℝ)^2) * (σ / j)) := by field_simp; ring
    _ ≤ ((S j).card : ℝ) * (4 * (ρ / (R j : ℝ)^2) * (σ / j)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = m ρ σ j := by
      rw [← nsmul_eq_mul, ← sum_const, m]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨⟨hp₁, _⟩, ⟨hp₂, _⟩, _⟩ := mem_S.mp hp
      exact (twin_volume (hrj.trans hp₁) (hrj.trans hp₂) hr hr2 hs hs2).symm

end PPC.Shell
