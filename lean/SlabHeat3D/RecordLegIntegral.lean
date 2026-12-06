import SlabHeat3D.MixedRecord
import SlabHeat3D.TentExchange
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
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
/-- Instantaneous signed output product, before either long time has
been integrated. Its momentum rows are the coefficients of Y_ai. -/
def instantRecord (W : Root) (a : ℝ) : Mat := fun i j => nativeIntegrand W 0 i j a

theorem phased_instant (W : Root) (ξ a : ℝ) (i j : J) :
    portPhase ξ a*instantRecord W a i j=nativeIntegrand W ξ i j a := by
  simp [instantRecord,nativeIntegrand,portPhase]

theorem instant_integrable (i j : J) :
    Integrable (fun a => instantRecord U a i j) positiveTimes :=
  (native_face_identification hν he hs 0).1 i j

private theorem phase_add (ξ a b : ℝ) :
    portPhase ξ (a+b)=portPhase ξ a*portPhase ξ b := by
  simp only [portPhase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem mixed_phase_integral (C : Mat) (ξ : ℝ) :
    (∫ z,portPhase ξ (z.1+z.2)*mixedRecord C (instantRecord U z.1)
      (instantRecord U z.2) ∂outerTimes)=signedContraction C (nativeFace U ξ) := by
  letI : SFinite positiveTimes := by unfold positiveTimes; infer_instance
  let f := fun i j a => nativeIntegrand U ξ i j a
  have k (i j) : Integrable (f i j) positiveTimes :=
    (native_face_identification hν he hs ξ).1 i j
  let g := fun (r : (I × I) × (J × J)) (z : ℝ × ℝ) =>
    recordCoefficient C r*(f (.inr r.1.1) r.2.1 z.1*f (.inr r.1.2) r.2.2 z.2)
  have i (r) : Integrable (g r) outerTimes :=
    ((k _ _).mul_prod (k _ _)).const_mul _
  rw [←mixed_record_diagonal]
  refine (integral_congr_ae (g:=fun z => ∑ r,g r z) ?_).trans ?_
  · filter_upwards with z
    rw [phase_add,mixedRecord,Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp only [g,f]
    rw [←phased_instant,←phased_instant]
    ring
  rw [integral_finset_sum _ (fun r _ => i r),mixedRecord]
  apply sum_congr rfl
  intro r _
  dsimp only [g,outerTimes]
  rw [integral_const_mul,integral_prod_mul]
  rfl

theorem mixed_phase_split (W : Root) (C : Mat) (ξ u : ℝ) (z : ℝ × ℝ) :
    portPhase ξ (u+(z.1+z.2))*mixedRecord C (instantRecord W z.1) (instantRecord W z.2)=
      portPhase ξ u*(portPhase ξ (z.1+z.2)*mixedRecord C (instantRecord W z.1)
        (instantRecord W z.2)) := by
  rw [phase_add,mul_assoc]

end
end SlabHeat3D
