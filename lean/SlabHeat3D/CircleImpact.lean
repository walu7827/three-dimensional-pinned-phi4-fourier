import SlabHeat3D.ImpactSeries
import SlabHeat3D.FaceHSApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology

private theorem impact_periodic (d X ℓ l q : ℝ) (s : Bool) :
    Function.Periodic (fun k => impactSymbol d X ℓ k l q s) (2*π) := by
  intro k
  simp only [impactSymbol,impactTerm,impactFactor,impactTime,firstWall,normalTravel,
    wallReflectivity,bandFrequency,Real.sin_add_two_pi,Real.cos_add_two_pi]

/-- R6 (45) on the frame variables of (51). On the null grazing set
use the paper's zero convention. -/
def faceImpactSymbol (ν ℓ l q : ℝ) (a : PacketPoint) (s : Bool) : ℂ :=
  if (fourier 1 a.2.1).im=0 then 0 else
    (impact_periodic (limitingNormalMass ν a.2.2.1 a.2.2.2) a.1 ℓ l q s).lift a.2.1

theorem face_impact_symbol_ray (ν X ℓ l q : ℝ) {k : ℝ} (hk : Real.sin k≠0)
    (y z : WaveCircle) (s : Bool) :
    faceImpactSymbol ν ℓ l q (X,(k:WaveCircle),y,z) s=
      impactSymbol (limitingNormalMass ν y z) X ℓ k l q s := by
  have e := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at e
  simp only [faceImpactSymbol,e,Complex.exp_ofReal_mul_I_im,if_neg hk]
  exact (impact_periodic _ _ _ _ _ _).lift_coe k

end
end SlabHeat3D
