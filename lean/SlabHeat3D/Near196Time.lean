import SlabHeat3D.Near196Term
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J k

theorem cont196 (A : Mat) (x : X) (f : X →ₗ[ℂ] ℂ) :
    Continuous (fun t => ‖f (propagateSlots A t x)‖) :=
  (f.continuous_of_finiteDimensional.comp (continuous_pi (propagate_continuous A x))).norm

theorem short196 (A : Mat) (x : X) (f : X →ₗ[ℂ] ℂ) {R : ℝ} {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) R)))
    (unit : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R),‖w t‖≤1) (D : ℝ) :
    ‖f (layerIntegral A R w x)‖≤(∫ t in Icc (0:ℝ) D,‖f (propagateSlots A t x)‖)+
      ‖f (layerIntegral A R ((Ioi D).indicator w) x)‖ := by
  let μ := volume.restrict (Icc (0:ℝ) R)
  let z := fun t => w t • propagateSlots A t x
  have i : Integrable z μ := integrable_pi_iff.mpr fun v =>
    (weighted_cont_mem hw (propagate_continuous A x v)).integrable (by norm_num)
  let L := f.toContinuousLinearMap
  have g := L.integrable_comp i
  have h := integral_add_compl (s:=Iic D) measurableSet_Iic g
  rw [compl_Iic,←integral_indicator measurableSet_Ioi] at h
  have tail : (Ioi D).indicator (fun t => L (z t))=fun t => L ((Ioi D).indicator w t • propagateSlots A t x) := by
    funext t
    by_cases b : t ∈ Ioi D
    · rw [Set.indicator_of_mem b,Set.indicator_of_mem b]
    · rw [Set.indicator_of_notMem b,Set.indicator_of_notMem b,zero_smul,map_zero]
  have it : Integrable (fun t => (Ioi D).indicator w t • propagateSlots A t x) μ :=
    integrable_pi_iff.mpr fun v =>
      (weighted_cont_mem (hw.indicator measurableSet_Ioi) (propagate_continuous A x v)).integrable
        (by norm_num)
  rw [tail,L.integral_comp_comm it,L.integral_comp_comm i] at h
  change ‖L (∫ t,z t ∂μ)‖≤_
  rw [←h]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have sub : Iic D ∩ Icc (0:ℝ) R ⊆ Icc 0 D := fun _ ht => ⟨ht.2.1,ht.1⟩
  have b : IntegrableOn (fun t => ‖f (propagateSlots A t x)‖) (Icc (0:ℝ) D) :=
    (cont196 A x f).continuousOn.integrableOn_compact isCompact_Icc
  have d : Integrable (fun t => ‖f (propagateSlots A t x)‖) (μ.restrict (Iic D)) := by
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic]
    exact b.mono_set sub
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae g.restrict.norm d ?_).trans ?_)
  · filter_upwards [ae_mono Measure.restrict_le_self unit] with t ht
    change ‖f (w t • propagateSlots A t x)‖≤_
    rw [map_smul,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Iic]
  exact setIntegral_mono_set b (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun t => @sub t)

theorem amplified196 (hn : 0<n) {B : ℝ} (hb : 0<B) (ξ : ℝ) (x : ComplexSlots J 2)
    (j : ℕ) (q : Path191 (j+1)) (A : Mat)
    (f : ComplexSlots J (layerPred j+3) →ₗ[ℂ] ℂ) (D : ℝ) :
    ‖(Real.sqrt n:ℂ)*f (v191 A B ξ x (j+1) q)‖≤
      (∫ t in Icc (0:ℝ) D,‖f (propagateSlots A t (u191 A B ξ x j q))‖)+
        ‖(Real.sqrt n:ℂ)*f (late193 A B ξ x j q D)‖ := by
  let r := growingWindows B n
  let w := paperWeights r (fun _ => 1) ξ j
  let y := u191 A B ξ x j q
  have ne : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
  change ‖(Real.sqrt n:ℂ)*f ((Real.sqrt n:ℂ)⁻¹ • layerIntegral A (r j) w y)‖≤_
  unfold late193
  simp only [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ne,one_mul]
  exact short196 A y f (paper_weight_mem ξ (memLp_const (1:ℂ)) j) (window193 hb hn j ξ).2.2.2 D

end
end SlabHeat3D.EulerSum
