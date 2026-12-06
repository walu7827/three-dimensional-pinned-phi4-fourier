import SlabHeat3D.RecordAffine
import SlabHeat3D.WickTransfer
import SlabHeat3D.WickRecordSteps
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

/-- At fixed bath noise, the right cubic has three labelled cross
contractions. Pairing its remaining row gives the 6 and 18 terms.
The other possibility leaves the second derivative for the noise average. -/
theorem record_wick_slice (p q r s : J → ℝ) (t : ℝ) (w : BathSample M) :
    let X := fun x => chartRead U p (recordEndpoint U t (x,w))
    let Y := fun x => chartRead U q (recordEndpoint U t (x,w))
    let Z := chartRead U r
    let R := chartRead U s
    let a := oneCoefficientFlow U t p ⬝ᵥ r
    let b := oneCoefficientFlow U t q ⬝ᵥ r
    let e := oneCoefficientFlow U t p ⬝ᵥ s
    let f := oneCoefficientFlow U t q ⬝ᵥ s
    (∫ x,wickLeft (p ⬝ᵥ p) (X x) (Y x)*wickLeft (r ⬝ᵥ r) (Z x) (R x) ∂ρ)=
      ∫ x,(6*a^3*f+18*a^2*b*e)+3*(s ⬝ᵥ r)*wickSecond (p ⬝ᵥ p) a b (X x) (Y x) ∂ρ := by
  intro X Y Z R a b e f
  have x := record_endpoint_step hν he hs p r t w
  have y := record_endpoint_step hν he hs q r t w
  have z : WickStep (D r) R (fun _ => s ⬝ᵥ r) :=
    (WickStep.linear _ R).replace (fun _ => chart_read_direction hν he hs s r)
  obtain ⟨i,j,k⟩ := wick_left_steps (p ⬝ᵥ p) x y
  obtain ⟨l,m,o⟩ := wick_product_steps i j k z
  have h := wick_three_transfer hν he hs r l m o
  have y' := record_endpoint_step hν he hs q s t w
  have x' := record_endpoint_step hν he hs p s t w
  have g : WickStep (D s) (fun u => wickThird a b (X u) (Y u))
      (fun _ => 6*a^3*f+18*a^2*b*e) :=
    (y'.scale (6*a^3)).add (x'.scale (18*a^2*b))
  have v := record_parts hν he hs s g.growth
  simp_rw [g.value] at v
  have ia : Integrable (fun u => wickThird a b (X u) (Y u)*R u) ρ :=
    harmonic_integrable hν oneSpring he hs (g.growth.mul z.growth)
  have ib : Integrable (fun u => 3*(s ⬝ᵥ r)*wickSecond (p ⬝ᵥ p) a b (X u) (Y u)) ρ :=
    (harmonic_integrable hν oneSpring he hs k.growth).const_mul _
  have ic : Integrable (fun _ : Ph => 6*a^3*f+18*a^2*b*e) ρ :=
    harmonic_integrable hν oneSpring he hs g.next
  rw [integral_add ia ib,v] at h
  rw [integral_add ic ib,←h]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by unfold wickLeft; dsimp only [X,Y,Z,R]; ring

end
end SlabHeat3D
