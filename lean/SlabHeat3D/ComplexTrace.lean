import SlabHeat3D.TraceEnergy
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def cMass (v : ι → ℂ) := ∑ i, ‖v i‖^2
def cLength (v : ι → ℂ) := Real.sqrt (cMass v)

theorem c_mass_nonneg (v : ι → ℂ) : 0≤cMass v := sum_nonneg fun _ _ => sq_nonneg _

theorem c_length_sq (v : ι → ℂ) : cLength v^2=cMass v := Real.sq_sqrt (c_mass_nonneg v)

theorem c_mass_parts (v : ι → ℂ) :
    cMass v=legMass (fun i => (v i).re)+legMass (fun i => (v i).im) := by
  simp only [cMass,legMass,Complex.sq_norm,Complex.normSq_apply,sum_add_distrib]
  simp only [pow_two]

theorem real_length (v : ι → ℝ) : cLength (fun i => (v i : ℂ))=legLength v := by
  simp [cLength,cMass,legLength,legMass]

theorem single_length [DecidableEq ι] (i : ι) : cLength (Pi.single i 1)=1 := by
  simp [cLength,cMass,Pi.single_apply,apply_ite norm,ite_pow]

def complexTrace (F : ℝ → ι → κ → ℝ) (v : ι → ℂ) (t : ℝ) (o : κ) :=
  ∑ i, v i*(F t i o : ℂ)

theorem complex_trace_mass (F : ℝ → ι → κ → ℝ) (v : ι → ℂ) (t : ℝ) :
    cMass (complexTrace F v t)=legMass (traceSum F (fun i => (v i).re) t)+
      legMass (traceSum F (fun i => (v i).im) t) := by
  rw [c_mass_parts]
  simp [complexTrace,Complex.re_sum,Complex.im_sum]
  rfl

variable {F : ℝ → ι → κ → ℝ} {C : ℝ}

theorem TraceBound.complex_cont (h : TraceBound F C) (v : ι → ℂ) (r : ℝ) (o : κ) :
    Continuous (fun t => complexTrace F v (t+r) o) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul
    (Complex.continuous_ofReal.comp ((h.cont i o).comp (continuous_id.add continuous_const)))

theorem TraceBound.length_cont (h : TraceBound F C) (v : ι → ℂ) (r : ℝ) :
    Continuous (fun t => cLength (complexTrace F v (t+r))) :=
  (continuous_finset_sum _ fun o _ => (h.complex_cont v r o).norm.pow 2).sqrt

theorem TraceBound.complex_energy (h : TraceBound F C) (v : ι → ℂ) {r : ℝ} (hr : 0≤r) :
    let f := fun t => cLength (complexTrace F v (t+r))^2
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)≤C*cMass v := by
  intro f
  have a := h.energy (fun i => (v i).re) r hr
  have b := h.energy (fun i => (v i).im) r hr
  unfold f
  simp only [c_length_sq,complex_trace_mass]
  refine ⟨a.1.add b.1,?_⟩
  rw [integral_add a.1 b.1,c_mass_parts,mul_add]
  exact add_le_add a.2 b.2

end
end SlabHeat3D
