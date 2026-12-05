import SlabHeat3D.FourthContractions
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

def fourthCube (U : Root) (r : J → ℝ) (x : Ph) :=
  chartRead U r x^3-3*(r ⬝ᵥ r)*chartRead U r x

theorem fourth_cube_growth (U : Root) (r : J → ℝ) : TG (fourthCube U r) :=
  ((chartRead U r).hasTemperateGrowth.pow 3).sub
    ((Function.HasTemperateGrowth.const _).mul (chartRead U r).hasTemperateGrowth)

theorem fourth_cross_growth (U : Root) (p q r : J → ℝ) : TG (fourthCross U p q r) := by
  have h (v w : J → ℝ) : TG (fourthPair U v w) :=
    ((chartRead U v).hasTemperateGrowth.mul (chartRead U w).hasTemperateGrowth).sub
      (Function.HasTemperateGrowth.const _)
  exact ((Function.HasTemperateGrowth.const _).mul (h r q)).add
    ((Function.HasTemperateGrowth.const _).mul (h r p))

theorem fourth_cross_pair (p q r v w : J → ℝ) :
    (∫ x,fourthCube W r x*fourthTriple W p q x*fourthPair W v w x ∂ρ)=
      ∫ x,fourthCross W p q r x*fourthPair W v w x ∂ρ := by
  let X := fourthPair W v w
  let Y := fun x => (v ⬝ᵥ r)*chartRead W w x+(w ⬝ᵥ r)*chartRead W v x
  let g := fourthFirst W p q r
  let h := fourthSecond W p q r
  let k := 6*(p ⬝ᵥ r)^2*(q ⬝ᵥ r)
  let z := 2*(v ⬝ᵥ r)*(w ⬝ᵥ r)
  obtain ⟨a,b,c⟩ := fourth_cross_steps hν he hs p q r
  obtain ⟨d,l⟩ := fourth_test_steps hν he hs r v w
  obtain ⟨A,B,j,o,s⟩ := fourth_product_steps a b c d l
  have ix : Integrable (fun x => k*X x) ρ :=
    (harmonic_integrable hν unitSpring he hs d.growth).const_mul _
  have iy : Integrable (fun x => h x*Y x) ρ :=
    harmonic_integrable hν unitSpring he hs (c.growth.mul l.growth)
  have ig : Integrable (fun x => (3*z)*g x) ρ :=
    (harmonic_integrable hν unitSpring he hs b.growth).const_mul _
  have iz : (∫ x,X x ∂ρ)=0 := (return_centered_mean hν he hs v w).2
  have gz : (∫ x,g x ∂ρ)=0 := fourth_cross_center hν he hs p q r
  have step := wick_three_transfer hν he hs r j o s
  change (∫ x,fourthTriple W p q x*X x*fourthCube W r x ∂ρ)=
    ∫ x,k*X x+3*(h x*Y x)+(3*z)*g x ∂ρ at step
  have ip : Integrable (fun x => k*X x+3*(h x*Y x)) ρ := ix.add (iy.const_mul _)
  rw [integral_add ip ig,integral_add ix (iy.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,iz,gz,mul_zero,mul_zero,zero_add,add_zero] at step
  have parts := record_parts hν he hs r (c.mul d).growth
  simp_rw [(c.mul d).value] at parts
  change (∫ x,h x*X x*chartRead W r x ∂ρ)=∫ x,k*X x+h x*Y x ∂ρ at parts
  rw [integral_add ix iy,integral_const_mul,iz,mul_zero,zero_add] at parts
  have it : Integrable (fun x => h x*X x*chartRead W r x) ρ :=
    harmonic_integrable hν unitSpring he hs ((c.mul d).growth.mul (chartRead W r).hasTemperateGrowth)
  have eq (x) : fourthCross W p q r x*X x=3*(h x*X x*chartRead W r x-k*X x) := by
    unfold fourthCross fourthPair h fourthSecond k
    rw [dotProduct_comm r q,dotProduct_comm r p]
    ring
  change (∫ x,fourthCube W r x*fourthTriple W p q x*X x ∂ρ)=∫ x,fourthCross W p q r x*X x ∂ρ
  simp_rw [eq,show ∀ x,fourthCube W r x*fourthTriple W p q x*X x=
    fourthTriple W p q x*X x*fourthCube W r x from fun x => by ring]
  rw [step,integral_const_mul,integral_sub it ix,parts,integral_const_mul,iz,mul_zero,sub_zero]

end
end SlabHeat3D
