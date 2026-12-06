import SlabHeat3D.Clock211Physical
import SlabHeat3D.ReadReplacement
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "Y" => complexObservable p zero_le_one a U
local notation "X" => ComplexSlots J (k+2)
local notation "H" => Lp ℂ 2 G
local notation "L" => equilibriumAction ν 1 ε
local notation "TG" => Function.HasTemperateGrowth

private theorem add213 {f g : Phase n M → ℂ} (hf : TG f) (hg : TG g) :
    L (f+g)=L f+L g := by
  have e {u v : Phase n M → ℝ} (hu : TG u) (hv : TG v) (z : Phase n M) :
      generator ν 1 ε 0 (fun y => u y+v y) z=generator ν 1 ε 0 u z+generator ν 1 ε 0 v z := by
    simpa [Fin.sum_univ_two] using trial_sum_generator ν 1 ε 0 univ (fun _ => 1)
      (a:=![u,v]) (by intro i; fin_cases i <;> simp [hu,hv]) z
  funext z
  have r := e (Complex.reCLM.hasTemperateGrowth.comp hf) (Complex.reCLM.hasTemperateGrowth.comp hg) z
  have i := e (Complex.imCLM.hasTemperateGrowth.comp hf) (Complex.imCLM.hasTemperateGrowth.comp hg) z
  simp only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply] at r i
  simp only [equilibriumAction,Function.comp_def,Pi.add_apply,Complex.add_re,Complex.add_im,r,i,
    Complex.ofReal_add]
  ring

private def lift213 (F : X →ₗ[ℝ] (Phase n M → ℂ)) (m : ∀ x,MemLp (F x) 2 G) :
    X →L[ℝ] H := LinearMap.toContinuousLinearMap
  { toFun := fun x => (m x).toLp _
    map_add' := by
      intro x y
      apply Lp.ext
      exact (m _).coeFn_toLp.trans (by
        rw [map_add,←MemLp.toLp_add]
        exact (MemLp.coeFn_toLp _).symm)
    map_smul' := by
      intro c x
      apply Lp.ext
      exact (m _).coeFn_toLp.trans (by
        rw [map_smul,RingHom.id_apply,←MemLp.toLp_const_smul]
        exact (MemLp.coeFn_toLp _).symm) }

theorem growth213 (x : X) : TG (O x) :=
  grade_growth (physical_grade_spec p zero_le_one a U x)

def gradeMap213 : X →L[ℝ] H :=
  lift213 ((physicalGradeMap p zero_le_one a U).restrictScalars ℝ)
    (fun x => temperate_complex_mem p zero_le_one a (growth213 p a s x))

private def action213 : X →ₗ[ℝ] (Phase n M → ℂ) where
  toFun x := L (O x)
  map_add' x y := by
    rw [show O (x+y)=O x+O y from map_add (physicalGradeMap p zero_le_one a U) x y]
    exact add213 (growth213 p a s x) (growth213 p a s y)
  map_smul' c x := by
    rw [show O (c • x)=c • O x from
      map_smul ((physicalGradeMap p zero_le_one a U).restrictScalars ℝ) c x,RingHom.id_apply]
    simpa only [Complex.coe_smul] using real_action199 (ν:=ν) (ε:=ε) (growth213 p a s x) c

def generatorMap213 : X →L[ℝ] H :=
  lift213 (action213 p a s) (fun x => temperate_complex_mem p zero_le_one a
    (action_growth (growth213 p a s x) ν 1 ε))

def driftMap213 : X →L[ℝ] H :=
  (gradeMap213 p a s).comp (harmonicOperator U (k+1))

theorem grade_ae213 (x : X) : (gradeMap213 p a s x : Phase n M → ℂ) =ᵐ[G] O x :=
  (temperate_complex_mem p zero_le_one a (growth213 p a s x)).coeFn_toLp

theorem generator_ae213 (x : X) : (generatorMap213 p a s x : Phase n M → ℂ) =ᵐ[G] L (O x) :=
  (temperate_complex_mem p zero_le_one a (action_growth (growth213 p a s x) ν 1 ε)).coeFn_toLp

theorem grade_eq213 (x : X) : gradeMap213 p a s x=Y x :=
  Lp.ext ((grade_ae213 p a s x).trans (observable_grade211 p a s x).symm)

theorem on_generator213 (x : X) :
    OnGenerator ν 1 ε (gradeMap213 p a s x) (generatorMap213 p a s x) := by
  have t := growth213 p a s x
  exact ⟨Complex.re ∘ O x,Complex.im ∘ O x,Complex.reCLM.hasTemperateGrowth.comp t,
    Complex.imCLM.hasTemperateGrowth.comp t,(grade_ae213 p a s x).trans
      (ae_of_all _ fun z => (Complex.re_add_im _).symm),generator_ae213 p a s x⟩

end
end SlabHeat3D.EulerSum
