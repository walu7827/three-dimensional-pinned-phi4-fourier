import SlabHeat3D.IntegratedHessian
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

def faceSign (o : BathPort M) : ℂ := if o.1 then -1 else 1

def portLeg (n : ℕ) (o : BathPort M) : SlabCoord (Site n M) := .inr (heatSite o)

def faceInitial (a b : J) : ℂ :=
  ∑ o : BathPort M,if a=portLeg n o then (if b=portLeg n o then faceSign o else 0) else 0

/-- The quadratic Wick polynomial with Hessian H. In energy coordinates
the harmonic covariance is the identity. -/
def wickTwo {X : Type*} [Fintype X] [DecidableEq X] (H : X → X → ℂ) (z : X → ℝ) :=
  (1/2:ℂ)*∑ a,∑ b,H a b*((z a:ℂ)*z b-if a=b then 1 else 0)

theorem face_initial_sigma (V : Mat) (x : Phase n M) :
    wickTwo faceInitial (energyChart V x)=(sigma x.2:ℂ) := by
  unfold wickTwo faceInitial
  simp only [sum_mul]
  rw [show (∑ a : J,∑ b : J,∑ o : BathPort M,
      (if a=portLeg n o then (if b=portLeg n o then faceSign o else 0) else 0)*
        ((energyChart V x a:ℂ)*energyChart V x b-if a=b then 1 else 0))=
      ∑ o : BathPort M,faceSign o*((x.2 (heatSite o):ℂ)*x.2 (heatSite o)-1) by
        simp_rw [sum_comm (s:=univ (α:=J)) (t:=univ (α:=BathPort M))]
        simp [ite_mul,portLeg,energyChart] ]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [faceSign,heatSite,sigma,←sq]
  ring

def faceTimeHessian (V : Mat) (t : ℝ) (a b : J) :=
  cPair signedPorts (fun o => (fullFaceTrace V t a o:ℂ)) (fun o => (fullFaceTrace V t b o:ℂ))

theorem transport_face (V : Mat) (t : ℝ) :
    transportedHessian V faceInitial t=faceTimeHessian V t := by
  funext a b
  rw [transportedHessian,faceTimeHessian,signed_ports_pair]
  unfold cPair faceInitial
  simp only [mul_sum,sum_mul]
  simp_rw [sum_comm (s:=univ (α:=J)) (t:=univ (α:=BathPort M))]
  simp [mul_ite,ite_mul,faceSign,fullFaceTrace,portLeg,energyColumn]

theorem face_time_integrable (a b : J) :
    IntegrableOn (fun t => faceTimeHessian U t a b) (Ioi 0) := by
  have h := ((full_face_energy hν hg he hs).entry_bound (signed_ports_bound M)
    (r:=0) (s:=0) le_rfl le_rfl 0 a b).1
  change IntegrableOn (fun t => portEntry (fullFaceTrace U) signedPorts 0 0 0 a b t) (Ioi 0) at h
  simpa [portEntry,portPhase,faceTimeHessian] using h

theorem integrated_face (V : Mat) (ξ : ℝ) :
    integratedHessian (Ioi 0) (faceTimeHessian V) ξ=faceHessian V ξ := by
  funext a b
  simp only [integratedHessian,faceTimeHessian,faceHessian,portKernel,portEntry,add_zero]

end
end SlabHeat3D
