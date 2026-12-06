import SlabHeat3D.MirrorPerturbation
import SlabHeat3D.TwoTimeWick
import SlabHeat3D.MirrorWickTransition
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Ph" => Phase n M

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape)
  (X : ∀ i,(a i).Input n M)

/-- Each summand can have its own degree and summation graph.
Scalar factors may be included in a vertex weight. -/
def diagramSum (W : Root) (x : Ph) := ∑ i,(X i).test W x

theorem sum_transition {t : ℝ} (ht : 0≤t) :
    harmonicTransition U t (diagramSum a X U)=
      fun x => ∑ i,harmonicTransition U t ((X i).test U) x := by
  funext x
  exact integral_finset_sum univ (fun i _ => diagram_path_integrable hν he hs (X i) ht x)

/-- Reflection is needed only on the total test, even when different
summands have nonzero means. -/
theorem sum_transition_odd {t : ℝ} (ht : 0≤t)
    (odd : ∀ x,diagramSum a X U (slabReflection x)= -diagramSum a X U x) (x : Ph) :
    harmonicTransition U t (diagramSum a X U) (slabReflection x)=
      -harmonicTransition U t (diagramSum a X U) x := by
  have e (i) : harmonicTransition U t ((X i).test U) (slabReflection x)=
      harmonicTransition U t ((X i).test U ∘ slabReflection) x :=
    congrFun (diagram_reflection hν he hs (X i) ht).symm x
  rw [sum_transition hν he hs a X ht]
  simp_rw [e]
  unfold harmonicTransition
  simp only [Function.comp_apply]
  rw [←integral_finset_sum univ (fun i _ => reflected_path_integrable hν he hs (X i) ht x),
    ←integral_finset_sum univ (fun i _ => diagram_path_integrable hν he hs (X i) ht x)]
  change (∫ w,diagramSum a X U (slabReflection (referencePath U (x,w) t)) ∂bathLaw M)=
    -(∫ w,diagramSum a X U (referencePath U (x,w) t) ∂bathLaw M)
  simp_rw [odd,integral_neg]

theorem sum_transition_growth {t : ℝ} (ht : 0≤t) :
    Function.HasTemperateGrowth (harmonicTransition U t (diagramSum a X U)) := by
  rw [sum_transition hν he hs a X ht]
  apply Function.HasTemperateGrowth.sum
  intro i _
  rw [diagram_transition hν he hs (X i) ht]
  exact energy_tensor_growth _ _ _

theorem sum_force_odd {t : ℝ} (ht : 0≤t)
    (odd : ∀ x,diagramSum a X U (slabReflection x)= -diagramSum a X U x) (x : Ph) :
    let B := hartreePerturbation (hartreeProfile n M hν zero_le_one he hs)
    let f := harmonicTransition U t (diagramSum a X U)
    B f (slabReflection x)= -B f x :=
  mirror_perturbation hν he hs
    ((sum_transition_growth hν he hs a X ht).1.differentiable (by simp))
    (sum_transition_odd hν he hs a X ht odd) x

end
end SlabHeat3D.EulerSum
