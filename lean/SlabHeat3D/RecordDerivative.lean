import SlabHeat3D.QuarticAreaIdentity
import SlabHeat3D.HarmonicQuadraticInput
import SlabHeat3D.HartreePerturbation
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

/-- R1, the actual reference evolution of the signed bath source. -/
def recordSource (W : Root) (a : ℝ) : Ph → ℂ :=
  harmonicTransition W a (fun x => (sigma x.2:ℂ))

theorem record_momentum_energy {a : ℝ} (ha : 0≤a) (i : I) (x : Ph) :
    fderiv ℝ (recordSource U a) x (momentumDirection i)=
      ∑ b,faceTimeHessian U a (.inr i) b*(energyChart U x b:ℂ) := by
  let H := faceTimeHessian U a
  let l := fun b => Complex.ofRealCLM.comp (energyLeg U b)
  have d (b : J) : HasFDerivAt (fun y => (energyChart U y b:ℂ)) (l b) x :=
    (l b).hasFDerivAt
  have s (b c : J) : H b c=H c b := by
    unfold H faceTimeHessian
    rw [signed_ports_pair,signed_ports_pair]
    exact sum_congr rfl fun o _ => by ring
  have f := (HasFDerivAt.fun_sum (u:=univ) (fun (b : J) _ =>
    HasFDerivAt.fun_sum (u:=univ) (fun (c : J) _ =>
      (((d b).mul (d c)).sub_const (if b=c then (1:ℂ) else 0)).const_mul (H b c)))).const_mul
        (1/2:ℂ)
  rw [show recordSource U a=fun y => wickTwo H (energyChart U y) from
    funext (harmonic_sigma_transition hν oneSpring he hs ha)]
  have e (b : J) : l b (momentumDirection i)=if b=.inr i then 1 else 0 := by
    simp [l,energy_leg_momentum,apply_ite]
  change fderiv ℝ (fun y => (1/2:ℂ)*∑ b,∑ c,H b c*
    (((fun z => (energyChart U z b:ℂ))*(fun z => (energyChart U z c:ℂ))) y-
      (if b=c then 1 else 0))) x _=_
  rw [f.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,smul_eq_mul,e,mul_add,mul_ite,mul_zero,mul_one,
    sum_add_distrib,sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [s _ (.inr i)]
  rw [sum_comm (f:=fun b c => if b=Sum.inr i then H b c*(energyChart U x c:ℂ) else 0)]
  simp only [sum_ite_eq',Finset.mem_univ,ite_true,H]
  ring

end
end SlabHeat3D
