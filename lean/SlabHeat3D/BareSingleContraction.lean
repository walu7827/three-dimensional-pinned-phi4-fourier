import SlabHeat3D.BareSingleLeg
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

private theorem twice_killed (p r s v w : J → ℝ) :
    ∃ g k,WickStep (D v) (returnFourth W r s) g ∧ WickStep (D w) g k ∧
      (∫ x,returnFourth W p p x*k x ∂ρ)=0 := by
  obtain ⟨g,a,b⟩ := return_fourth_steps hν he hs r s v w
  refine ⟨g,_,a,b,?_⟩
  obtain ⟨i,t⟩ := return_fourth_pair hν he hs p p r s
  obtain ⟨j,u⟩ := return_fourth_pair hν he hs p p r r
  simp only [pow_two,mul_add,mul_left_comm (returnFourth W p p _)]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    t,u,mul_zero,mul_zero,add_zero]

private theorem cube_times_leg (p w r s : J → ℝ) :
    (∫ x,chartRead W w x*(fourthCube W p x*returnFourth W r s x) ∂ρ)=
      ∫ x,returnFourth W p w x*returnFourth W r s x ∂ρ := by
  obtain ⟨i,t⟩ := return_fourth_pair hν he hs r s p p
  have j : Integrable (fun x => returnFourth W p w x*returnFourth W r s x) ρ :=
    harmonic_integrable hν zero_le_one he hs
      ((fourth_row_step hν he hs p w p).growth.mul (fourth_row_step hν he hs r s p).growth)
  have e (x) : chartRead W w x*(fourthCube W p x*returnFourth W r s x)=
      returnFourth W p w x*returnFourth W r s x+
        (3*(p ⬝ᵥ w))*(returnFourth W r s x*(chartRead W p x*chartRead W p x-p ⬝ᵥ p)) := by
    unfold returnFourth recordWick wickLeft fourthCube
    ring
  simp_rw [e]
  rw [integral_add j (i.const_mul _),integral_const_mul,t,mul_zero,add_zero]

/-- Test :v w: :p^4: against a pure fourth row. Both choices of the
contracted quadratic leg survive, each with four choices of the p leg.
The two-leg contraction is orthogonal to the test. -/
theorem bare_single_contraction (p v w r s : J → ℝ) :
    (∫ x,fourthPair W v w x*(returnFourth W p p x*returnFourth W r s x) ∂ρ)=
      4*(p ⬝ᵥ v)*(∫ x,returnFourth W p w x*returnFourth W r s x ∂ρ)+
      4*(p ⬝ᵥ w)*(∫ x,returnFourth W p v x*returnFourth W r s x ∂ρ) := by
  obtain ⟨g,k,a,b,z⟩ := twice_killed hν he hs p r s v w
  have c := bare_pure_step hν he hs p v
  have d := bare_pure_step hν he hs p w
  have t := bare_move_leg hν he hs v (fourth_linear_step hν he hs w v) (c.mul a)
  rw [dotProduct_comm w v] at t
  have u := bare_move_leg hν he hs w d b
  rw [z] at u
  have i : Integrable (fun x => chartRead W w x*(fourthCube W p x*returnFourth W r s x)) ρ :=
    harmonic_integrable hν zero_le_one he hs
      ((chartRead W w).hasTemperateGrowth.mul ((fourth_cube_growth W p).mul a.growth))
  have j : Integrable (fun x => returnFourth W p p x*chartRead W w x*g x) ρ :=
    harmonic_integrable hν zero_le_one he hs ((c.growth.mul (chartRead W w).hasTemperateGrowth).mul b.growth)
  have l : Integrable (fun x => fourthCube W p x*g x) ρ :=
    harmonic_integrable hν zero_le_one he hs ((fourth_cube_growth W p).mul b.growth)
  simp_rw [sub_mul,mul_assoc (4*(p ⬝ᵥ w))] at u
  rw [integral_sub j (l.const_mul _),integral_const_mul] at u
  have e (x) : chartRead W w x*(4*(p ⬝ᵥ v)*fourthCube W p x*returnFourth W r s x+
      returnFourth W p p x*g x)=
      4*(p ⬝ᵥ v)*(chartRead W w x*(fourthCube W p x*returnFourth W r s x))+
      returnFourth W p p x*chartRead W w x*g x := by ring
  unfold fourthPair
  simp_rw [mul_comm (chartRead W v _) (chartRead W w _)]
  rw [t]
  simp_rw [e]
  rw [integral_add (i.const_mul _) j,integral_const_mul,cube_times_leg hν he hs,
    sub_eq_zero.mp u,bare_cube_transfer hν he hs p v a]

end
end SlabHeat3D
