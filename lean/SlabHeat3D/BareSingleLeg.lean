import SlabHeat3D.BarePartsLimit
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

/-- Moving one Wick leg removes the contraction internal to the left slot. -/
theorem bare_move_leg (v : J → ℝ) {F G A B : Ph → ℝ}
    (a : WickStep (D v) F A) (b : WickStep (D v) G B) :
    (∫ x,(F x*chartRead W v x-A x)*G x ∂ρ)=∫ x,F x*B x ∂ρ := by
  have e := record_parts hν he hs v (a.mul b).growth
  simp_rw [(a.mul b).value] at e
  have i := harmonic_integrable hν zero_le_one he hs (a.next.mul b.growth)
  have j := harmonic_integrable hν zero_le_one he hs (a.growth.mul b.next)
  have k := harmonic_integrable hν zero_le_one he hs
    ((a.growth.mul b.growth).mul (chartRead W v).hasTemperateGrowth)
  simp_rw [show ∀ x,(F x*chartRead W v x-A x)*G x=
    F x*G x*chartRead W v x-A x*G x from fun x => by ring]
  change Integrable (fun x => A x*G x) ρ at i
  change Integrable (fun x => F x*B x) ρ at j
  change Integrable (fun x => F x*G x*chartRead W v x) ρ at k
  rw [integral_sub k i,e,integral_add i j,add_sub_cancel_left]

theorem bare_cube_step (p v : J → ℝ) :
    WickStep (D v) (fourthCube W p) (fun x => 3*(p ⬝ᵥ v)*fourthPair W p p x) := by
  have a := fourth_linear_step hν he hs p v
  exact (a.cube.sub (a.scale (3*(p ⬝ᵥ p)))).replace (fun x => by unfold fourthPair; ring)

theorem bare_pure_step (p v : J → ℝ) :
    WickStep (D v) (returnFourth W p p) (fun x => 4*(p ⬝ᵥ v)*fourthCube W p x) :=
  (fourth_row_step hν he hs p p v).replace (fun x => by unfold fourthTriple fourthCube; ring)

theorem bare_cube_transfer (p v : J → ℝ) {F G : Ph → ℝ} (a : WickStep (D v) F G) :
    (∫ x,returnFourth W p v x*F x ∂ρ)=∫ x,fourthCube W p x*G x ∂ρ := by
  simpa only [returnFourth,recordWick,wickLeft,fourthPair,pow_two,fourthCube] using
    bare_move_leg hν he hs v (bare_cube_step hν he hs p v) a

/-- The two cross contractions of the pure fourth rows. The disconnected
internal term in R1 (4) is absent because both rows are Wick ordered. -/
def bareTwoContractions (p v r s : J → ℝ) :=
  6*(p ⬝ᵥ r)^3*(v ⬝ᵥ s)+18*(p ⬝ᵥ r)^2*(v ⬝ᵥ r)*(p ⬝ᵥ s)

theorem bare_fourth_contractions (p v r s : J → ℝ) :
    (∫ x,returnFourth W p v x*returnFourth W r s x ∂ρ)=bareTwoContractions p v r s := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  obtain ⟨a,b,c⟩ := fourth_cross_steps hν he hs r s p
  obtain ⟨d,e,f⟩ := fourth_cross_steps hν he hs r r p
  have t := wick_three_transfer hν he hs p
    ((a.scale (3*(r ⬝ᵥ v))).add (d.scale (s ⬝ᵥ v)))
    ((b.scale (3*(r ⬝ᵥ v))).add (e.scale (s ⬝ᵥ v)))
    ((c.scale (3*(r ⬝ᵥ v))).add (f.scale (s ⬝ᵥ v)))
  rw [integral_const,probReal_univ,one_smul] at t
  rw [bare_cube_transfer hν he hs p v (fourth_row_step hν he hs r s v)]
  simp_rw [mul_comm (fourthCube W p _),fourthCube,t]
  unfold bareTwoContractions
  rw [dotProduct_comm r p,dotProduct_comm s p,dotProduct_comm s v,dotProduct_comm r v]
  ring

end
end SlabHeat3D
