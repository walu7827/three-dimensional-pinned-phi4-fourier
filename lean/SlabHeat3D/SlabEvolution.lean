import SlabHeat3D.FrameImageEnergy
import SlabHeat3D.FullFaceTrace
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

/-- R6 (44), the complex extension of the actual energy evolution.
The coefficient kernel has the input index first. -/
def slabEvolution (t : ℝ) (x : E → ℂ) (i : E) :=
  ∑ a,x a*(coefficientEntry U t a i:ℂ)

def faceIndex (o : BathPort M) : E := .inr (heatSite o)

theorem slab_evolution_real (t : ℝ) (x : E → ℝ) (i : E) :
    slabEvolution U t (fun a => (x a:ℂ)) i=(oneStateFlow U t x i:ℂ) := by
  have h := coefficient_state_flow_duality U (Pi.single i 1) x t
  rw [single_dotProduct,one_mul, dotProduct_comm] at h
  rw [←h]
  simp only [slabEvolution,coefficientEntry,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

theorem slab_evolution_zero (x : E → ℂ) : slabEvolution U 0 x=x := by
  funext i
  simp [slabEvolution,coefficient_entry_zero,apply_ite Complex.ofReal,mul_ite]

theorem slab_evolution_sub (t : ℝ) (x y : E → ℂ) :
    slabEvolution U t (x-y)=slabEvolution U t x-slabEvolution U t y := by
  funext i
  simp only [slabEvolution,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem slab_evolution_cont {ι : Type*} [TopologicalSpace ι]
    {t : ι → ℝ} {x : ι → E → ℂ} (ht : Continuous t) (hx : Continuous x) (i : E) :
    Continuous (fun r => slabEvolution U (t r) (x r) i) :=
  continuous_finset_sum _ fun a _ => ((continuous_apply a).comp hx).mul
    (Complex.continuous_ofReal.comp ((coefficient_cont U a i).comp ht))

theorem reading_length_cont {ι κ : Type*} [TopologicalSpace ι] [Fintype κ]
    {x : ι → κ → ℂ} (h : ∀ i,Continuous (fun t => x t i)) :
    Continuous (fun t => cLength (x t)) :=
  (continuous_finset_sum _ fun i _ => (h i).norm.pow 2).sqrt

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem slab_evolution_contract {t : ℝ} (ht : 0≤t) (x : E → ℂ) :
    cLength (slabEvolution A t x)≤cLength x := by
  have z := transpose_coeff_bound (by norm_num)
    (coefficient_array_contract (n:=n) (M:=M) hν unitSpring he hs ht) x
  rw [one_mul] at z
  simpa only [slabEvolution,mul_comm] using z

/-- The two faces together satisfy (44) with its original factor. -/
theorem slab_evolution_ports (x : E → ℂ) :
    let f := fun t => cLength (fun o => slabEvolution A t x (faceIndex o))^2
    IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi (0:ℝ),f t)≤(1/2)*cMass x := by
  simpa only [add_zero] using
    (full_face_energy hν unitSpring he hs).complex_energy x (le_refl 0)

end
end SlabHeat3D
