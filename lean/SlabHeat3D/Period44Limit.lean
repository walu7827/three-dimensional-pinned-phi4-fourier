import SlabHeat3D.Period44Constant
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

theorem period44_small {e : ℕ → ℝ} (z : Tendsto e atTop (𝓝 0)) (ν : ℝ) :
    Tendsto (fun n => periodError44 ν (e n) n) atTop (𝓝 0) := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt
  rw [Real.sqrt_zero] at t
  have g := (((z.const_mul 3).mul_const (1/ν^2)).add (t.const_mul 2))
  have b := ((g.const_mul (1+1/ν^2)).const_mul (1+1/ν^2)).const_mul (30*(1+1/ν^2)^4)
  simpa only [periodError44,greenError44,mul_zero,zero_mul,add_zero] using
    (((z.mul_const (staticCost44 ν)).const_mul (1/ν^2)).add b)

/-- R14 §4, the diagonal used when the two e_l legs are contracted.
The same real constant works for every allowed sequence. The comparison
is asserted eventually, with an actual self-consistent root at that size. -/
theorem r14_diagonal (p : 0<ν) :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)] (e : ℕ → ℝ) (a : ∀ n,0≤e n)
      (ℓ A : ℝ),0<ℓ → 0≤A → (∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) →
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,
        (Real.sqrt (slabVolume n (m n)))⁻¹*cLength (fun i =>
          delta44 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) ν (e n)
            (.inl i) (.inl i)/(e n:ℂ)^2-(d:ℂ))<δ := by
  obtain ⟨d,b⟩ := walk44_constant p
  refine ⟨d,?_⟩
  intro m _ e a ℓ A hl ha aspect scale δ pos
  have hm := clock_transverse_growth ha m aspect
  have z := (flight_coupling_limits a scale).1
  have t := (period44_small z ν).add (b m hm)
  rw [add_zero] at t
  have w := z.const_mul 3
  rw [mul_zero] at w
  filter_upwards [w.eventually_lt_const (pow_pos p 4),
    scale.eventually (lt_mem_nhds hl),t.eventually (gt_mem_nhds pos)] with n s h k
  have hp : 0<e n := (a n).lt_of_ne (by
    intro r
    rw [←r,zero_pow (by decide : 2≠0),mul_zero] at h
    exact lt_irrefl _ h)
  let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
  have g := diagonal44_compare (scaledPosition44 W ν (e n))
    (positionLead44 (barePeriodic ν n (m n))⁻¹) d d
  rw [sub_self,abs_zero,add_zero] at g
  exact ⟨s,(g.trans (add_le_add (period44_position p (a n) s hp) le_rfl)).trans_lt k⟩

end
end SlabHeat3D.EulerSum
