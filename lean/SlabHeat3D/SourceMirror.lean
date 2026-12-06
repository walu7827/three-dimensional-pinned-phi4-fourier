import SlabHeat3D.PacketMirrorTest
import SlabHeat3D.SlabEvolution
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

private theorem drift_reflection (i j : J) :
    energyDriftMatrix W (packetMirror i) (packetMirror j)=energyDriftMatrix W i j := by
  have a (r t : Site n M) : W (mirrorSite r) (mirrorSite t)=W r t :=
    congrFun (congrFun (energy_root_mirror hν unitSpring he hs) r) t
  have b (r : Site n M) : friction (mirrorSite r)=friction r := by
    have e : r.1.rev=0 ↔ r.1=Fin.last n := by
      rw [←Fin.rev_last n,Fin.rev_inj]
    have k : r.1.rev=Fin.last n ↔ r.1=0 := by
      rw [←Fin.rev_zero n,Fin.rev_inj]
    unfold friction
    change (if r.1.rev=0 then (1:ℝ) else 0)+(if r.1.rev=Fin.last n then 1 else 0)=_
    simp only [e,k,add_comm]
  cases i <;> cases j <;>
    simp [energyDriftMatrix,packetMirror,Matrix.fromBlocks,Matrix.diagonal_apply,a,b]

private def reflectLeg : (J → ℝ) →L[ℝ] (J → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z ∘ packetMirror
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coefficient_mirror (t : ℝ) (i j : J) :
    coefficientEntry W t (packetMirror i) (packetMirror j)=coefficientEntry W t i j := by
  have c : Commute reflectLeg (oneCoefficientOperator W) := by
    apply ContinuousLinearMap.ext
    intro z
    funext r
    change (∑ a,energyDriftMatrix W a (packetMirror r)*z a)=
      ∑ a,energyDriftMatrix W a r*z (packetMirror a)
    rw [←Equiv.sum_comp packetMirror (fun a => energyDriftMatrix W a (packetMirror r)*z a)]
    simp_rw [drift_reflection hν he hs]
  have e : reflectLeg (Pi.single (packetMirror j) 1)=Pi.single j 1 := by
    funext a
    change (Pi.single (packetMirror j) 1 : J → ℝ) (packetMirror a)=_
    simp [Pi.single_apply]
  have v := congrArg (fun A : (J → ℝ) →L[ℝ] (J → ℝ) =>
    A (Pi.single (packetMirror j) 1)) (c.smul_right t).exp_right.eq
  simp only [ContinuousLinearMap.mul_apply,e] at v
  exact congrFun v i

/-- Mirror the entire board in the energy chart. The two face signs
exchange, without conjugating the Fourier phase. -/
theorem face_hessian_mirror (ξ : ℝ) (i j : J) :
    faceHessian W ξ (packetMirror i) (packetMirror j)= -faceHessian W ξ i j := by
  have e (s : Bool) (p : Face M) : packetMirror (faceIndex (n:=n) (s,p))=faceIndex (!s,p) := by
    cases s <;> simp [faceIndex,heatSite,left,right,packetMirror,mirrorSite]
  have r (t : ℝ) (a : J) (s : Bool) (p : Face M) :
      fullFaceTrace W t (packetMirror a) (s,p)=fullFaceTrace W t a (!s,p) := by
    change coefficientEntry W t _ (faceIndex (s,p))=coefficientEntry W t a (faceIndex (!s,p))
    have h := coefficient_mirror hν he hs t a (faceIndex (!s,p))
    rwa [e,Bool.not_not] at h
  unfold faceHessian portKernel portEntry
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  simp only [signed_ports_pair,Fintype.sum_prod_type,Fintype.sum_bool,r,Bool.not_true,Bool.not_false,
    if_true,Bool.false_eq_true,if_false,mul_neg,mul_one,neg_mul,sum_neg_distrib]
  ring

end
end SlabHeat3D
