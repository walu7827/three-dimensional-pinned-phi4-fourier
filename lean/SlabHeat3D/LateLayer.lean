import SlabHeat3D.LatePhaseZero
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable {b : ℝ → ℂ} {N T : ℝ}

omit [NeZero M] in
theorem late_sym {f : ℝ → ComplexSlots J k}
    (h : ∀ v,LatePhaseZero b N T (fun η => f η v)) (v : Fin k → J) :
    LatePhaseZero b N T (fun η => symSlots (f η) v) := by
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply]
  exact (late_phase_sum univ (fun p η => f η (slotPerm p v))
    (fun p _ => h (slotPerm p v))).scale _

theorem late_raise (A : Mat) {f : ℝ → ComplexSlots J (k+1)}
    (h : ∀ v,LatePhaseZero b N T (fun η => f η v)) (v : Fin (k+3) → J) :
    LatePhaseZero b N T (fun η => complexRaise A (f η) v) := by
  have a (u : Fin (k+3) → J) :
      LatePhaseZero b N T (fun η => rawRise A (symSlots (f η)) u) := by
    simp only [rawRise,sum_apply,attachThree,attachLeg,complexMomentumSlice]
    apply late_phase_sum
    intro i _
    exact (((late_sym h _).scale _).scale _).scale _
  simp only [raise_average,Pi.smul_apply,smul_eq_mul]
  exact (late_sym (f:=fun η => rawRise A (symSlots (f η))) a v).scale _

/-- For fixed output and input slots, all frequency dependence in
one propagation integral is in the incoming coefficient and the phase. -/
theorem late_layer (B : Mat) {f : ℝ → ComplexSlots J k}
    (h : ∀ v,LatePhaseZero b N T (fun η => f η v))
    {R : ℝ} {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) R)))
    (v : Fin k → J) :
    LatePhaseZero b N T (fun η =>
      layerIntegral B R (fun t => w t*portPhase (η/N) t) (f η) v) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 R)
  let a := fun (u : Fin k → J) t => (tensorEntry (coefficientEntry B t) v u:ℂ)
  have ca (u) : Continuous (a u) := by
    have p := coefficient_cont B
    unfold a tensorEntry
    fun_prop
  have iw (u) : Integrable (fun t => w t*a u t) μ :=
    (weighted_cont_mem hw (ca u)).integrable (by norm_num)
  have pos : ∀ᵐ t ∂μ,0≤t := (ae_restrict_mem measurableSet_Icc).mono fun _ ht => ht.1
  let d := fun u η => (∫ t,portPhase (η/N) t*(w t*a u t) ∂μ)*f η u
  have hd (u) : LatePhaseZero b N T (d u) := (h u).delay pos (iw u)
  have eq (η : ℝ) :
      layerIntegral B R (fun t => w t*portPhase (η/N) t) (f η) v=∑ u,d u η := by
    have m := weighted_cont_mem hw (phase_cont (η/N))
    have g (u) : Integrable (fun t => w t*portPhase (η/N) t*(a u t*f η u)) μ :=
      (weighted_cont_mem m ((ca u).mul continuous_const)).integrable (by norm_num)
    rw [layer_apply B m]
    simp only [propagateSlots,mul_sum]
    rw [integral_finset_sum _ (fun u _ => g u)]
    apply sum_congr rfl; intro u _
    unfold d
    rw [←integral_mul_const]
    apply integral_congr_ae; filter_upwards with t
    unfold a; ring
  simp_rw [eq]
  exact late_phase_sum univ d (fun u _ => hd u)

theorem late_iterates (B : Mat) (R : ℕ → ℝ) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    {K : ℝ → ComplexSlots J 2} (h : ∀ v,LatePhaseZero b N T (fun η => K η v))
    (j : ℕ) (v : Fin (layerPred j+1) → J) :
    LatePhaseZero b N T (fun η => layerY B R (paperWeights R w (η/N)) (K η) j v) := by
  induction j with
  | zero => exact h v
  | succ j ih =>
    let a := fun t => if j=0 then w t else ((1-t/R j:ℝ):ℂ)
    have m : MemLp a 2 (volume.restrict (Icc (0:ℝ) (R j))) := by
      by_cases z : j=0
      · subst j
        simpa only [a,if_true] using hw
      · have c : Continuous a := by simp only [a,if_neg z]; fun_prop
        rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
        exact (c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have e (ξ) : paperWeights R w ξ j=fun t => a t*portPhase ξ t := by
      funext t; by_cases z : j=0 <;> simp [paperWeights,a,trianglePhase,z]
    simp_rw [layerY,e]
    exact late_layer B (late_raise B⁻¹ ih) m v

end
end SlabHeat3D
