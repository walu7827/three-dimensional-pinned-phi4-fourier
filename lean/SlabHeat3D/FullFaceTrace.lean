import SlabHeat3D.MacroDensityLimits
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
local notation "Quad" => J → J → ℂ

/-- R6 (44), on all energy coordinates, with both ends included. -/
def fullFaceTrace (V : Mat) (t : ℝ) (a : J) (o : BathPort M) :=
  coefficientEntry V t a (.inr (heatSite o))

theorem full_face_action (V : Mat) (t : ℝ) (z : J → ℝ) :
    traceSum (fullFaceTrace V) z t=readPorts (oneStateFlow V t z) := by
  funext o
  have h := coefficient_state_flow_duality V (Pi.single (.inr (heatSite o)) 1) z t
  rw [single_dotProduct,one_mul] at h
  unfold traceSum fullFaceTrace coefficientEntry readPorts
  rw [←h,dotProduct_comm]
  rfl

theorem full_face_energy : TraceBound (fullFaceTrace U) (1/2) := by
  refine ⟨by norm_num,fun i o => coefficient_cont U i _,?_⟩
  intro v r hr f
  have h := state_port_energy (n:=n) (M:=M) hν hg he hs v hr
  unfold f
  simp_rw [full_face_action]
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

/-- L_n of (44). This is the Hessian, before the factor 1/2
in a quadratic Wick observable. -/
def faceHessian (V : Mat) (ξ : ℝ) : Quad :=
  portKernel (fullFaceTrace V) signedPorts 0 0 ξ

theorem face_hessian_bound (ξ : ℝ) : PairBound (faceHessian U ξ) (1/2) :=
  (full_face_energy hν hg he hs).kernel_bound (signed_ports_bound M) le_rfl le_rfl ξ

theorem face_hessian_symmetric (V : Mat) (ξ : ℝ) (a b : J) :
    faceHessian V ξ a b=faceHessian V ξ b a := by
  unfold faceHessian portKernel portEntry
  simp_rw [signed_ports_pair]
  apply integral_congr_ae; filter_upwards with t
  congr 1
  apply sum_congr rfl; intro o _
  ring

end
end SlabHeat3D
