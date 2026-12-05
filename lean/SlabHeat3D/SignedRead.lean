import SlabHeat3D.FaceAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)

/-- The restriction of the original signed read (44) to a time set.
The first test is a real basis vector of the energy space. -/
def signedRead (x : E → ℂ) (ξ : ℝ) (S : Set ℝ) (i : E) :=
  ∫ t in S,portTest (fullFaceTrace U) signedPorts 0 0 ξ (Pi.single i 1) x t

def bothRead (x : E → ℂ) (φ : ℝ → ℂ) (S : Set ℝ) :=
  faceAction U x false φ S+faceAction U x true φ S

def impactSign (v : Bool) : ℂ := if v then -1 else 1

theorem port_phase_cont (ξ : ℝ) : Continuous (portPhase ξ) := by
  unfold portPhase
  fun_prop

theorem signed_read_split (x : E → ℂ) (ξ : ℝ) {S : Set ℝ} {B : ℝ} (ha : S ⊆ Set.Icc 0 B) :
    signedRead U x ξ S=faceAction U x false (portPhase ξ) S-faceAction U x true (portPhase ξ) S := by
  funext i
  have a (v : Bool) : IntegrableOn (fun t => faceIntegrand U x v (portPhase ξ) t i) S volume := (face_integrand_cont U x v (port_phase_cont ξ) i).integrableOn_Icc.mono_set ha
  rw [Pi.sub_apply,faceAction,faceAction,←integral_sub (a false) (a true),signedRead]
  apply integral_congr_ae
  filter_upwards with t
  rw [portTest,add_zero,signed_ports_pair,Fintype.sum_prod_type,Fintype.sum_bool]
  have e (o : BathPort M) : complexTrace (fullFaceTrace U) (Pi.single i 1) t o=
      (coefficientEntry U t i (faceIndex o):ℂ) := by
    simp only [complexTrace,Pi.single_apply,ite_mul,one_mul,zero_mul,
      sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  simp only [e,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,neg_mul,
    sum_neg_distrib,faceIntegrand]
  change portPhase ξ t*(-(∑ p,(coefficientEntry U t i (faceIndex (true,p)):ℂ)*
    faceSignal U x true t p)+(∑ p,(coefficientEntry U t i (faceIndex (false,p)):ℂ)*
    faceSignal U x false t p))=_
  ring

theorem signed_read_error (x : E → ℂ) (ξ : ℝ) {S : Set ℝ} {B : ℝ} (ha : S ⊆ Set.Icc 0 B)
    (v : Bool) :
    cLength (signedRead U x ξ S-impactSign v • bothRead U x (portPhase ξ) S)=
      2*cLength (faceAction U x (!v) (portPhase ξ) S) := by
  rw [signed_read_split U x ξ ha,bothRead]
  have e (y : E → ℂ) : cLength ((2:ℂ) • y)=2*cLength y := by
    rw [coeff_smul]; norm_num
  cases v
  · simp only [impactSign,Bool.false_eq_true,if_false,one_smul,Bool.not_false]
    let a := faceAction U x false (portPhase ξ) S
    let b := faceAction U x true (portPhase ξ) S
    rw [show a-b-(a+b)=(-1:ℂ) • ((2:ℂ) • b) by rw [neg_smul,one_smul,two_smul]; abel,
      coeff_smul,e,norm_neg,norm_one,one_mul]
  · simp only [impactSign,if_true,neg_smul,one_smul,Bool.not_true]
    let a := faceAction U x false (portPhase ξ) S
    let b := faceAction U x true (portPhase ξ) S
    rw [show a-b- -(a+b)=(2:ℂ) • a by rw [two_smul]; abel,e]

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem signed_read_full (x : E → ℂ) (ξ : ℝ) :
    signedRead A x ξ (Set.Ioi 0)=(fun i => ∑ j,faceHessian A ξ i j*x j) := by
  funext i
  have e := (full_face_energy (n:=n) (M:=M) hν unitSpring he hs).kernel_test
    (signed_ports_bound M) le_rfl le_rfl ξ (Pi.single i 1) x
  simpa [signedRead,faceHessian,cPair,Pi.single_apply,ite_mul] using e.symm

end
end SlabHeat3D
