import SlabHeat3D.Triple218Physical
import SlabHeat3D.Local203Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)

open private integral_size203 from SlabHeat3D.Local203Integral

private theorem split218 {u v : ℝ} (up : 0≤u) (uv : u≤v) {f : ℝ → X} (cf : Continuous f) :
    (∫ t in Ioc (0:ℝ) v,f t)=(∫ t in Ioc (0:ℝ) u,f t)+∫ t in Ioc u v,f t := by
  simpa only [intervalIntegral.integral_of_le up,intervalIntegral.integral_of_le uv,
    intervalIntegral.integral_of_le (up.trans uv)] using
    (intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (cf.intervalIntegrable 0 u) (cf.intervalIntegrable u v)).symm

private theorem major218 {u v C : ℝ} (up : 0≤u) {f : ℝ → X} (cf : Continuous f)
    (h : ∀ t ∈ Ioc u v,layerSize (f t)≤C*markDecay t) :
    layerSize (∫ t in Ioc u v,f t)≤C*(∫ t in Ioc u v,markDecay t) := by
  have j : IntegrableOn markDecay (Ioc u v) :=
    ((mark_decay_cont v).integrableOn_compact isCompact_Icc).mono_set
      (fun _ ht => ⟨up.trans ht.1.le,ht.2⟩)
  rw [←integral_const_mul]
  exact integral_size203 cf.integrableOn_Ioc (j.const_mul C)
    ((ae_restrict_mem measurableSet_Ioc).mono h)

/-- R24 after (218). The endpoint R may cross the fixed cutoff T.
Zero extension permits both truncation and removal of the scalar
damping even when R is small. -/
theorem cut_damping218 {R T d C : ℝ} (rp : 0≤R) (tp : 0≤T) (dp : 0≤d) (cp : 0≤C)
    {f : ℝ → X} (cf : Continuous f) (past : ∀ t,R≤t → f t=0)
    (h : ∀ t ∈ Icc (0:ℝ) R,layerSize (f t)≤C*markDecay t) :
    layerSize ((∫ t in Icc (0:ℝ) R,Real.exp (-d*t) • f t)-(∫ t in Icc (0:ℝ) T,f t))≤
      13*C*(delay193 T+d*T) := by
  let L := max R T
  let g := fun t => Real.exp (-d*t) • f t
  have cg : Continuous g := Continuous.smul (by fun_prop) cf
  have all (t : ℝ) (ht : 0≤t) : layerSize (f t)≤C*markDecay t := by
    rcases le_total t R with hr|hr
    · exact h t ⟨ht,hr⟩
    rw [past t hr,←pack_norm204,map_zero,norm_zero]
    exact mul_nonneg cp (mark_decay_pos ht).le
  have eq : (∫ t in Ioc (0:ℝ) R,g t)=(∫ t in Ioc (0:ℝ) L,g t) := by
    rw [split218 rp (le_max_left R T) cg]
    have z : (∫ t in Ioc R L,g t)=0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      simp [g,past t ht.1.le]
    rw [z,add_zero]
  have small := major218 (C:=d*T*C) (v:=T) le_rfl (cg.sub cf) (by
    intro t ht
    rw [show g t-f t=(Real.exp (-d*t)-1) • f t by rw [sub_smul,one_smul],
      ←pack_norm204,map_smul,norm_smul,pack_norm204,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp) ht.1.le))),mul_assoc]
    exact mul_le_mul (by nlinarith [Real.add_one_le_exp (-d*t),mul_le_mul_of_nonneg_left ht.2 dp])
      (all t ht.1.le) (layer_size_nonneg _) (mul_nonneg dp tp))
  have late := major218 (C:=C) (v:=L) tp cg (by
    intro t ht
    have hp := tp.trans ht.1.le
    unfold g
    rw [←pack_norm204,map_smul,norm_smul,pack_norm204,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (layer_size_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp) hp))).trans (all t hp))
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,eq,
    split218 tp (le_max_right R T) cg,add_sub_right_comm,
    ←integral_sub cg.integrableOn_Ioc cf.integrableOn_Ioc,←pack_norm204,map_add]
  refine (norm_add_le _ _).trans ?_
  rw [pack_norm204,pack_norm204]
  have short : (∫ t in Ioc (0:ℝ) T,markDecay t)≤13 := by
    rw [←integral_Icc_eq_integral_Ioc]
    exact mark_decay_integral tp
  refine (add_le_add (small.trans (mul_le_mul_of_nonneg_left short (by positivity)))
    (late.trans (mul_le_mul_of_nonneg_left (return_mark_tail tp) cp))).trans_eq ?_
  unfold delay193
  ring

end
end SlabHeat3D.EulerSum
