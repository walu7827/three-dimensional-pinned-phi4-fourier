import SlabHeat3D.EndpointSignal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

private theorem carrier_period (j : ℕ) (k : ℝ) :
    (((-1:ℝ)^j*(k+2*π):ℝ):WaveCircle)=(((-1:ℝ)^j*k:ℝ):WaveCircle) := by
  have h : ((k+2*π:ℝ):WaveCircle)=(k:WaveCircle) := by
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  rcases neg_one_pow_eq_or ℝ j with e|e
  · rw [e,one_mul,one_mul,h]
  · rw [e,neg_one_mul,neg_one_mul,AddCircle.coe_neg,AddCircle.coe_neg,h]

private theorem endpoint_period (ν B η : ℝ) (F : PacketPoint → ℂ) (X : ℝ) (y z : WaveCircle) :
    Function.Periodic (fun k => endpointFourier ν B η F X k y z true) (2*π) := by
  intro k
  simp only [endpointFourier,endpointSignal,endpointLeg,rayEndpoint,rayPosition,rayGap,
    firstWall,normalTravel,wallReflectivity,bandFrequency,Real.sin_add_two_pi,
    Real.cos_add_two_pi,carrier_period]

/-- Positive branch of (113) on the wave torus, in the paper's scaled
position X. The time a runs over (0,B] and the travel time is ℓa. -/
def reflectedBulkSymbol (ν B η : ℝ) (F : PacketPoint → ℂ) (x : PacketPoint) :=
  (endpoint_period ν B η F x.1 x.2.2.1 x.2.2.2).lift x.2.1

private theorem endpoint_reverse (ν B η : ℝ) (F : PacketPoint → ℂ) (X k : ℝ) (y z : WaveCircle) :
    endpointFourier ν B η F X (-k) (-y) (-z) true=
      endpointFourier ν B η F X k y z false := by
  have e (w : WaveCircle) : fourier 1 (-w)=conj (fourier 1 w) := by
    rw [fourier_apply,smul_neg]
    exact fourier_neg'
  have b : firstWall true (-k)=firstWall false k := by simp [firstWall,waveSign]
  simp only [endpointFourier,endpointSignal,limitingNormalMass,e,Complex.conj_re,
    endpointLeg,rayEndpoint,rayPosition,rayGap,b,normalTravel,wallReflectivity,bandFrequency,
    Real.cos_neg,Real.sin_neg,abs_neg,mul_neg,AddCircle.coe_neg,branchAmplitude,
    Bool.false_eq_true,if_true,if_false]

/-- The negative branch reverses all momentum components of the
positive input. Both branches retain the same Fourier phase. -/
theorem reflected_bulk_branch (ν B η : ℝ) (F : PacketPoint → ℂ)
    (X k : ℝ) (y z : WaveCircle) (s : Bool) :
    branchAmplitude (reflectedBulkSymbol ν B η F) (X,(k:WaveCircle),y,z) s=
      endpointFourier ν B η F X k y z s := by
  cases s
  · change (endpoint_period ν B η F X (-y) (-z)).lift (-(k:WaveCircle))=_
    rw [←AddCircle.coe_neg,Function.Periodic.lift_coe]
    exact endpoint_reverse ν B η F X k y z
  · exact (endpoint_period ν B η F X y z).lift_coe k

end
end SlabHeat3D
