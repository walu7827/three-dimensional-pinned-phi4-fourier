import SlabHeat3D.IntegratedWickForce
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open scoped ComplexConjugate
local notation "cH" => hartreeProfile n M hν hg he hs
variable {R : ℝ} {w : ℝ → ℂ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

def HasIntegratedForce (V : Mat) (c : Field n M) (R : ℝ) (w : ℝ → ℂ) (f p : Ph → ℂ) : Prop :=
  ∀ x,let a := fun t => w t*hartreePerturbation c (harmonicTransition V t f) x
      Integrable a (volume.restrict (Icc 0 R)) ∧ (∫ t in Icc 0 R,a t)=p x

theorem integrated_force_add {f g' p q : Ph → ℂ} (hf : f ∈ phasePolys n M k)
    (hg' : g' ∈ phasePolys n M k) (a : HasIntegratedForce U cH R w f p)
    (b : HasIntegratedForce U cH R w g' q) : HasIntegratedForce U cH R w (f+g') (p+q) := by
  intro x
  let v := fun (u : Ph → ℂ) t => w t*hartreePerturbation cH (harmonicTransition U t u) x
  have e : v (f+g')=ᵐ[μ] fun t => v f t+v g' t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨i,h⟩ := harmonic_transition_lower hν hg he hs ht.1 hf
    obtain ⟨j,l⟩ := harmonic_transition_lower hν hg he hs ht.1 hg'
    have r : harmonicTransition U t (f+g')=harmonicTransition U t f+harmonicTransition U t g' :=
      funext fun y => integral_add (i y) (j y)
    unfold v
    rw [r,perturbation_add (phase_polys_growth h) (phase_polys_growth l),Pi.add_apply,mul_add]
  refine ⟨((a x).1.add (b x).1).congr e.symm,?_⟩
  exact (integral_congr_ae e).trans ((integral_add (a x).1 (b x).1).trans
    (congrArg₂ (·+·) (a x).2 (b x).2))

theorem integrated_force_smul {f p : Ph → ℂ} (hf : f ∈ phasePolys n M k)
    (a : HasIntegratedForce U cH R w f p) (z : ℂ) :
    HasIntegratedForce U cH R w (z • f) (z • p) := by
  intro x
  let v := fun (u : Ph → ℂ) t => w t*hartreePerturbation cH (harmonicTransition U t u) x
  have e : v (z • f)=ᵐ[μ] fun t => z*v f t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h := (harmonic_transition_lower hν hg he hs ht.1 hf).2
    have r : harmonicTransition U t (z • f)=z • harmonicTransition U t f :=
      funext fun _ => integral_const_mul _ _
    unfold v
    rw [r,perturbation_smul (phase_polys_growth h),Pi.smul_apply,smul_eq_mul,mul_left_comm]
  refine ⟨((a x).1.const_mul z).congr e.symm,?_⟩
  exact (integral_congr_ae e).trans ((integral_const_mul z _).trans (congrArg (z*·) (a x).2))

/-- Integrating the lower terms of the first collision against the
R21 weight still leaves degree at most five in the second collision. -/
theorem integrated_force_lower (hw : MemLp w 2 μ) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    ∃ p ∈ phasePolys n M (k+2),HasIntegratedForce U cH R w f p := by
  let W : Submodule ℂ (Ph → ℂ) := {
    carrier := {u | u ∈ phasePolys n M k ∧
      ∃ p ∈ phasePolys n M (k+2),HasIntegratedForce U cH R w u p}
    zero_mem' := by
      refine ⟨Submodule.zero_mem _,0,Submodule.zero_mem _,?_⟩
      intro x
      have e (t : ℝ) : harmonicTransition U t 0=0 := by funext y; simp [harmonicTransition]
      simp [e,hartreePerturbation]
    add_mem' := by
      rintro a b ⟨ha,p,hp,i⟩ ⟨hb,q,hq,j⟩
      exact ⟨Submodule.add_mem _ ha hb,p+q,Submodule.add_mem _ hp hq,
        integrated_force_add hν hg he hs ha hb i j⟩
    smul_mem' := by
      rintro z a ⟨ha,p,hp,i⟩
      exact ⟨Submodule.smul_mem _ _ ha,z • p,Submodule.smul_mem _ _ hp,
        integrated_force_smul hν hg he hs ha i z⟩ }
  have h : phasePolys n M k ≤ W := by
    apply wick_span_le hν hg he hs
    intro d hd K
    exact ⟨phase_polys_mono hd (wick_tensor_mem _ _ _),_,
      hartree_perturbation_degree cH (phase_polys_mono hd (wick_tensor_mem _ _ _)),
      integrated_wick_force hν hg he hs hw K⟩
  exact (h hf).2

end
end SlabHeat3D
