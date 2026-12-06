import SlabHeat3D.Join199Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "H" => harmonicAction U
variable {B : ℝ}

theorem sub201 (x y : ComplexSlots J k) :
    layerSize (x-y)≤layerSize x+layerSize y := by
  unfold layerSize
  rw [←add_div]
  exact div_le_div_of_nonneg_right (coeff_sub _ _) (Real.sqrt_nonneg _)

theorem integrate201 {t : ℝ} (ht : 0≤t) {f : ℝ → ComplexSlots J k}
    (c : Continuous f) {b : ℝ} (h : ∀ r ∈ Icc (0:ℝ) t,cLength (f r)≤b) :
    cLength (∫ r in Icc (0:ℝ) t,f r)≤t*b := by
  have i : Integrable f (volume.restrict (Icc 0 t)) :=
    c.continuousOn.integrableOn_compact isCompact_Icc
  have u := integrable_pi_iff.mp i
  rw [show (∫ r in Icc (0:ℝ) t,f r)=fun v => ∫ r in Icc (0:ℝ) t,f r v from
    funext (eval_integral u)]
  have a := length_integral_le (f:=f) u (integrable_const b)
    ((ae_restrict_mem measurableSet_Icc).mono h)
  rwa [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left ht,smul_eq_mul] at a

theorem phase_mean201 {R : ℝ} (hr : 0<R) (ξ : ℝ) (x : X) :
    layerSize (layerMean U R ξ x)≤layerSize x := by
  have c : Continuous (fun t => propagateSlots U t x) :=
    continuous_pi fun v => propagate_continuous U x v
  have b := integrate201 hr.le ((phase_cont ξ).smul c) (b:=cLength x) (by
    intro t ht
    rw [coeff_smul,port_phase_unit,one_mul]
    exact Real.sqrt_le_sqrt (propagate_contract p zero_le_one a s ht.1 x))
  rw [layerMean,smul_layer_size,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  unfold layerSize layerIntegral
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((inv_mul_le_iff₀ hr).mpr b) (Real.sqrt_nonneg _)

/-- Full first interval. Both endpoint values retain their phases. -/
theorem first_parts201 (A : Mat) {R : ℝ} (hr : 0≤R) (ξ : ℝ) (x : X) :
    let y := layerIntegral A R (portPhase ξ) x
    harmonicAction A y+((ξ:ℂ)*Complex.I) • y=
      portPhase ξ R • propagateSlots A R x-x := by
  let L := harmonicOperator A k
  let f := fun t => portPhase ξ t • propagateSlots A t x
  let d := (ξ:ℂ)*Complex.I
  have c : Continuous f := (phase_cont ξ).smul (continuous_pi fun v => propagate_continuous A x v)
  have u : Continuous (fun t => L (f t)) := L.continuous.comp c
  have v : Continuous (fun t => d • f t) := continuous_const.smul c
  have h (t) : HasDerivAt f (L (f t)+d • f t) t := by
    apply ((port_phase_deriv ξ t).smul (propagate_deriv A x t)).congr_deriv
    dsimp only [f,d,L]
    rw [harmonic_complex_scale,mul_smul,smul_comm (portPhase ξ t)]
    rfl
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=R)
    (fun t _ => h t) ((u.add v).intervalIntegrable ..)
  have i : Integrable f (volume.restrict (Icc 0 R)) :=
    c.continuousOn.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hr,←integral_Icc_eq_integral_Ioc,
    integral_add (u.continuousOn.integrableOn_compact isCompact_Icc)
      (v.continuousOn.integrableOn_compact isCompact_Icc),
    L.integral_comp_comm i,integral_smul,show f 0=x by simp [f,portPhase,propagate_zero] ] at e
  exact e

/-- The short-time consequence of (201), uniform on each bounded interval. -/
theorem move201 {t : ℝ} (ht : 0≤t) (x : X) :
    layerSize (propagateSlots U t x-x)≤t*layerSize (H x) := by
  let A := harmonicOperator U k
  have c : Continuous (fun r => propagateSlots U r (H x)) :=
    continuous_pi fun v => propagate_continuous U _ v
  have d (r : ℝ) : HasDerivAt (fun v => propagateSlots U v x) (propagateSlots U r (H x)) r := by
    apply (propagate_deriv U x r).congr_deriv
    rw [propagate_exponential,propagate_exponential]
    have q : Commute A (r • A) := by
      show A * (r • A) = (r • A) * A
      ext v
      simp
    exact DFunLike.congr_fun q.exp_right.eq x
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun r _ => d r) (c.intervalIntegrable ..)
  rw [propagate_zero,intervalIntegral.integral_of_le ht,←integral_Icc_eq_integral_Ioc] at e
  unfold layerSize
  rw [←e,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (integrate201 ht c (fun r h =>
    Real.sqrt_le_sqrt (propagate_contract p zero_le_one a s h.1 _))) (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
