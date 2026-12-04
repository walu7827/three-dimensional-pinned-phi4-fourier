import SlabHeat3D.GradeCurve
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "T" => trialVector hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)
variable {B : ℝ} {k : ℕ}

/-- A real basis of the whole interacting degree, realized by actual
polynomials. No independence or nonsingularity of raw monomials is assumed. -/
structure GradeFrame (k : ℕ) where
  size : ℕ
  basis : Module.Basis (Fin size) ℝ (Q (2*k+2))
  a : Fin size → Ph → ℝ
  degree : ∀ i, Pol (2*k+4) (a i)
  realizes : ∀ i, v (degree i).temperate=(basis i).val

local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he

theorem grade_frame_exists (k : ℕ) : Nonempty (Frame k) := by
  let b := Module.finBasis ℝ (Q (2*k+2))
  have e (i : Fin (Module.finrank ℝ (Q (2*k+2)))) :
      ∃ a : Ph → ℝ, ∃ h : Pol (2*k+4) a, v h.temperate=(b i).val := by
    obtain ⟨f,w⟩ := (b i).property.1
    exact ⟨f.val,f.property,w⟩
  choose a h w using e
  exact ⟨⟨_,b,a,h,w⟩⟩

def physicalGradeFrame (k : ℕ) : Frame k := Classical.choice (grade_frame_exists hν hg he k)

theorem frame_grade (b : Frame k) (i : Fin b.size) :
    v (b.degree i).temperate ∈ Q (2*k+2) := by
  rw [b.realizes]
  exact (b.basis i).property

def frameLift (b : Frame k) : (Fin b.size → ℂ) →L[ℂ] H :=
  ∑ i, (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin b.size => ℂ) i).smulRight (T (b.degree i).temperate)

theorem frame_lift_apply (b : Frame k) (x : Fin b.size → ℂ) :
    frameLift hν hg he b x=∑ i, x i • T (b.degree i).temperate := by
  rw [frameLift,ContinuousLinearMap.sum_apply]
  rfl

theorem frame_lift_repr (b : Frame k) (x : Q (2*k+2)) :
    frameLift hν hg he b (fun i => (b.basis.repr x i:ℂ))=ι₀ x.val := by
  have e := congrArg (fun y : Q (2*k+2) => y.val) (b.basis.sum_repr x)
  dsimp only at e
  rw [Submodule.coe_sum] at e
  rw [frame_lift_apply,←e,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Submodule.coe_smul,map_smul,←b.realizes,real_trial_complex,Complex.coe_smul]

end
end SlabHeat3D
