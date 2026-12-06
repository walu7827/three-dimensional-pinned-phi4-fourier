import SlabHeat3D.MomentumGrade
import SlabHeat3D.CenteredRead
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
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

include hν he
private theorem momentum_twice (i : I) {f g : Ph → ℝ} {d : ℝ}
    (a : WickStep (momentumDirection i) f g)
    (b : WickStep (momentumDirection i) g (fun _ => d)) :
    (∫ x,(x.2 i^2-1)*f x ∂G)=d := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have p : WickStep (momentumDirection i) (fun x => x.2 i) (fun _ => 1) :=
    (WickStep.linear _ (energyLeg (1:Mat) (.inr i))).replace
      (fun _ => by rw [energy_leg_momentum,if_pos rfl])
  have u := momentum_grade_parts hν unitSpring he i p.growth a.growth
  have v := momentum_grade_parts hν unitSpring he i (Function.HasTemperateGrowth.const 1) b.growth
  simp only [momentumD,a.value,p.value,←sq] at u
  simp only [momentumD,b.value,(WickStep.constant (momentumDirection i) 1).value,one_mul,sub_zero] at v
  rw [←u,←v]
  simp

/-- Two integrations by parts in the real Gibbs momentum. No position
covariance or change of density enters the quadratic source read. -/
theorem source_momentum_entry (V : Mat) (i : I) (a b : J) :
    (∫ x,(x.2 i^2-1)*centeredEntry V a b x ∂G)=
      2*(if a=.inr i then 1 else 0)*(if b=.inr i then 1 else 0) := by
  let d := fun j : J => if j=.inr i then (1:ℝ) else 0
  have h (j : J) : WickStep (momentumDirection i) (fun x => energyChart V x j) (fun _ => d j) :=
    (WickStep.linear _ (energyLeg V j)).replace (fun _ => energy_leg_momentum _ _ _)
  have u : WickStep (momentumDirection i) (centeredEntry V a b)
      (fun x => d a*energyChart V x b+d b*energyChart V x a) :=
    (((h a).mul (h b)).sub (.constant _ _)).replace (fun x => by ring)
  exact momentum_twice hν he i u (((h b).scale (d a) |>.add ((h a).scale (d b))).replace
    (fun _ => by change d a*d b+d b*d a=2*d a*d b; ring))

end
end SlabHeat3D
