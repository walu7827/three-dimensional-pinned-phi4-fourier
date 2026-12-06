import SlabHeat3D.Marks215Outside
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "Y" => (Fin d → J) × I
local notation "V" => slabVolume n M
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

def readMap215 (B : Mat) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d) :
    X →L[ℂ] (Y → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := read193 σ B h e c
    map_add' := by
      intro x y; funext z
      simp only [read193,Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro b x; funext z
      simp only [read193,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

theorem read_int215 (B : Mat) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {x : ℝ → X} (cx : Continuous x) {w : ℝ → ℝ} (cw : Continuous w) (z : Y) :
    read193 σ B h e c (∫ t,w t • x t ∂μ) z=
      ∫ t,(w t:ℂ)*read193 σ B h e c (x t) z ∂μ := by
  let f := readMap215 B h σ c e
  have i : Integrable (fun t => w t • x t) μ :=
    (cw.smul cx).continuousOn.integrableOn_compact isCompact_Icc
  have g := f.integrable_comp i
  change f (∫ t,w t • x t ∂μ) z=_
  rw [←f.integral_comp_comm i,eval_integral (integrable_pi_iff.mp g)]
  apply integral_congr_ae; filter_upwards with t
  change f (w t • x t) z=_
  rw [←Complex.coe_smul,map_smul,Pi.smul_apply]
  rfl

theorem sym_read215 (B : Mat) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    (x : X) {H : ℝ} (q : ∀ f : MarkLayout k d,size193 σ B h f c x≤H) :
    size193 σ B h e c (symSlots x)≤H := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  apply (div_le_iff₀ vp).mpr
  change cLength (readMap215 B h σ c e (symSlots x))≤_
  rw [symSlots,map_smul,map_sum]
  exact permutation_average_bound _ fun u => (div_le_iff₀ vp).mp (q (e.trans u.symm))

theorem read_lone215 (B : Mat) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {x : ℝ → X} (cx : Continuous x) {w : ℝ → ℝ} (cw : Continuous w)
    {b : ℝ → ℝ} (ib : Integrable b μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,|w t| *size193 σ B h e c (x t)≤b t) :
    size193 σ B h e c (∫ t,w t • x t ∂μ)≤∫ t,b t ∂μ := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  let f := readMap215 B h σ c e
  have i : Integrable (fun t => w t • x t) μ :=
    (cw.smul cx).continuousOn.integrableOn_compact isCompact_Icc
  have g := f.integrable_comp i
  apply (div_le_iff₀ vp).mpr
  change cLength (f (∫ t,w t • x t ∂μ))≤_
  rw [←f.integral_comp_comm i,←as_euclidean_norm,←asEuclidean.integral_comp_comm g,←integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (asEuclidean.integrable_comp g).norm (ib.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖asEuclidean (f (w t • x t))‖≤_
  rw [as_euclidean_norm,←Complex.coe_smul,map_smul,coeff_smul,Complex.norm_real,Real.norm_eq_abs]
  have u := q t ht
  rw [size193,←mul_div_assoc] at u
  exact (div_le_iff₀ vp).mp u

end
end SlabHeat3D.EulerSum
