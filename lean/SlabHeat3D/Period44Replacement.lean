import SlabHeat3D.Period44Native
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}

/-- R14 (125), contraction of the two position legs. For either physical
input one can replace the scaled diagonal by the same real scalar, uniformly
over time and frequency at the given input bound. Its remaining oscillatory
trace still needs the opposite-polarization argument of (93)–(96). -/
theorem r14_position_replacement (p : 0<ν) :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)] (e : ℕ → ℝ) (a : ∀ n,0≤e n)
      (ℓ A b : ℝ),0<ℓ → 0≤A → 0≤b → (∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) →
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,
        ∀ X t,PairBound X b → 0≤t →
          traceError44 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) ν (e n) d X t<δ := by
  obtain ⟨d,h⟩ := r14_diagonal p
  refine ⟨d,?_⟩
  intro m _ e a ℓ A b hl ha hb aspect scale δ pos
  let L := 36*(longRows44 ν b)^5
  have q : 0≤L := mul_nonneg (by norm_num) (pow_nonneg (long_rows44_nonneg _ _) _)
  have r : 0<1+L := by positivity
  filter_upwards [h m e a ℓ A hl ha aspect scale (δ/(1+L)) (div_pos pos r)] with n u
  obtain ⟨s,k⟩ := u
  refine ⟨s,fun X t x ht => (period44_native p (a n) s d hb x ht).trans_lt ?_⟩
  have z := mul_lt_mul_of_pos_left k r
  rw [mul_div_cancel₀ _ r.ne'] at z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show L≤1+L by linarith)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (coeff_nonneg _))) z

end
end SlabHeat3D.EulerSum
