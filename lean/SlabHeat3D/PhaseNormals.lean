import SlabHeat3D.GradientHeatLimit

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "V" => GradientVector n M
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase

local notation "Idx" => Bool × I
theorem phase_normal_lp (i : Idx) (k : ℕ) :
    MemLp (fun w : V => w i) (k:ℝ≥0∞) γ :=
  (memLp_id_gaussianReal' (μ:=0) («v»:=1) (k:ℝ≥0∞) (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Idx => gaussianReal 0 1) i)

theorem phase_normal_moments : MomentBound γ (fun w => ‖v w‖) := by
  refine ⟨measurable_gradient_vector.norm,fun _ => norm_nonneg _,fun k => ?_⟩
  have a : MemLp (gradientVectorPhase (n:=n) (M:=M)) (k:ℝ≥0∞) γ := by
    rw [memLp_prod_iff]
    constructor <;> rw [memLp_pi_iff] <;> intro i
    · exact phase_normal_lp (false,i) k
    · exact phase_normal_lp (true,i) k
  exact a.integrable_norm_pow'

theorem phase_normal_mean (i : Idx) : (∫ w,w i ∂γ)=0 :=
  ((measurePreserving_eval (fun _ : Idx => gaussianReal 0 1) i).hasLaw.integral_comp
    (f:=id) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

theorem phase_normal_cov (i j : Idx) :
    (∫ w,w i*w j ∂γ)=if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j
    rw [if_pos rfl]
    have hl := (measurePreserving_eval (fun _ : Idx => gaussianReal 0 1) i).hasLaw
    have hv := variance_of_integral_eq_zero (μ:=gaussianReal 0 1) (X:=id)
      measurable_id.aemeasurable (integral_id_gaussianReal (μ:=0) («v»:=1))
    simp_rw [←sq]
    exact (hl.integral_comp (f:=fun u : ℝ => u^2) (measurable_id.pow_const 2).aestronglyMeasurable).trans
      (hv.symm.trans variance_id_gaussianReal)
  · have a : iIndepFun (fun (i : Idx) (w : V) => w i) γ :=
      iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)
    rw [if_neg e,(a.indepFun e).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      phase_normal_mean,zero_mul]

def phaseUnit (i : Idx) : Ph :=
  if i.1 then momentumDirection i.2 else (Pi.single i.2 1,0)

theorem phase_normal_expand (L : Ph →L[ℝ] ℝ) (w : V) :
    L (v w)=∑ i,w i*L (phaseUnit i) := by
  have e : (∑ i,w i • phaseUnit i)=v w := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    ext i <;> simp [phaseUnit,gradientVectorPhase,Prod.fst_sum,Prod.snd_sum,
      momentumDirection,Pi.single_apply,Finset.sum_apply,mul_ite]
  rw [←e,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem phase_normal_linear (L : Ph →L[ℝ] ℝ) : (∫ w,L (v w) ∂γ)=0 := by
  have a (i : Idx) : MemLp (fun w : V => w i) 2 γ := by simpa using phase_normal_lp i 2
  simp_rw [phase_normal_expand]
  rw [integral_finset_sum _ (fun i _ => ((a i).integrable (by norm_num)).mul_const _)]
  simp_rw [integral_mul_const,phase_normal_mean,zero_mul,Finset.sum_const_zero]

theorem phase_normal_quadratic (L R : Ph →L[ℝ] ℝ) :
    (∫ w,L (v w)*R (v w) ∂γ)=∑ i,L (phaseUnit i)*R (phaseUnit i) := by
  have a (i : Idx) : MemLp (fun w : V => w i) 2 γ := by simpa using phase_normal_lp i 2
  let F := fun i j (w : V) => w i*w j*(L (phaseUnit i)*R (phaseUnit j))
  have m (i j) : Integrable (F i j) γ := ((a i).integrable_mul (a j)).mul_const _
  have e (w : V) : L (v w)*R (v w)=∑ i,∑ j,F i j w := by
    rw [phase_normal_expand,phase_normal_expand,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => m i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => m i j)]
  simp [F,integral_mul_const,phase_normal_cov,ite_mul]

end
end SlabHeat3D
