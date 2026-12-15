import PCFejerDefs

/-! Finite spectra on the unit circle. -/

open MeasureTheory Finset
open scoped ComplexConjugate
namespace PPC.Fejer
noncomputable section

abbrev modes (D : ℕ) := Icc (-(D : ℤ)) (D : ℤ)

def Band (D : ℕ) (f : Circle → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t, f t = ∑ n ∈ modes D, c n * fourier n t

variable {D E : ℕ} {f g : Circle → ℂ}

theorem wave {n : ℤ} (hn : n ∈ modes D) (a : ℂ) :
    Band D (fun t => a * fourier n t) := by
  refine ⟨fun j => if j = n then a else 0, fun t => ?_⟩
  rw [sum_eq_single_of_mem n hn]
  · simp
  · intro j _ hj
    simp [hj]

theorem band_sum {ι : Type*} (s : Finset ι) {F : ι → Circle → ℂ}
    (h : ∀ i ∈ s, Band D (F i)) : Band D (fun t => ∑ i ∈ s, F i t) := by
  unfold Band at h
  choose! c hc using h
  refine ⟨fun n => ∑ i ∈ s, c i n, fun t => ?_⟩
  simp only [sum_mul]
  rw [sum_comm (s := modes D)]
  exact sum_congr rfl (fun i hi => hc i hi t)

theorem Band.mul (hf : Band D f) (hg : Band E g) :
    Band (D + E) (fun t => f t * g t) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  simp_rw [ha, hb, sum_mul, mul_sum]
  refine band_sum _ fun i hi => band_sum _ fun j hj => ?_
  simp only [modes, mem_Icc] at hi hj
  have hn : i + j ∈ modes (D + E) := by simp only [modes, mem_Icc]; omega
  simpa only [fourier_add, mul_mul_mul_comm (a i) (b j)] using wave hn (a i * b j)

theorem Band.scale (hf : Band D f) (a : ℂ) :
    Band D (fun t => a * f t) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun n => a * c n, fun t => ?_⟩
  simp only [hc, mul_sum, mul_assoc]

theorem Band.sub (hf : Band D f) (hg : Band D g) : Band D (fun t => f t - g t) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun n => a n - b n, fun t => ?_⟩
  simp only [ha, hb, sub_mul, sum_sub_distrib]

theorem Band.continuous (hf : Band D f) : Continuous f := by
  obtain ⟨a, ha⟩ := hf
  rw [funext ha]
  fun_prop

theorem int_cont {V : Type*} [NormedAddCommGroup V] {f : Circle → V}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_wave (n : ℤ) (t : Circle) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply]
  exact _root_.Circle.norm_coe _

theorem orth (n m : ℤ) :
    (∫ t : Circle, fourier n t * fourier (-m) t) = if m = n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) m
  simp only [fourierCoeff, smul_eq_mul, Pi.single_apply, AddCircle.integral_haarAddCircle,
    inv_one, one_smul, mul_comm (fourier (-m) _)] at h
  exact h

theorem extract {s : Finset ℤ} {c : ℤ → ℂ}
    (hf : ∀ t, f t = ∑ n ∈ s, c n * fourier n t) {m : ℤ} (hm : m ∈ s) :
    (∫ t, f t * fourier (-m) t) = c m := by
  simp_rw [hf, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, orth, mul_ite, mul_one, mul_zero, sum_ite_eq, ite_eq_left hm]
  · exact fun _ _ => int_cont (by fun_prop)

theorem energy_eq {s : Finset ℤ} {c : ℤ → ℂ}
    (hf : ∀ t, f t = ∑ n ∈ s, c n * fourier n t) :
    (∫ t, ‖f t‖ ^ 2) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hfc : Continuous f := by rw [funext hf]; fun_prop
  have he (t : Circle) : ((‖f t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, conj (c n) * (f t * fourier (-n) t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    conv_lhs => rhs; rw [hf]
    simp only [map_sum, map_mul, mul_sum, fourier_neg]
    exact sum_congr rfl (fun _ _ => by ring)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, extract hf hn, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  · exact fun _ _ => int_cont (by fun_prop)

theorem Band.at_zero (hf : Band D f) :
    ‖f 0‖ ^ 2 ≤ (2 * (D : ℝ) + 1) * ∫ t, ‖f t‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hf
  have hcard : ((modes D).card : ℝ) = 2 * D + 1 := by
    rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
    push_cast
    ring
  rw [energy_eq hc, hc, ← hcard]
  simp only [fourier_eval_zero, mul_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (modes D) (fun _ => (1 : ℝ)) (fun i => ‖c i‖)

end
end PPC.Fejer
