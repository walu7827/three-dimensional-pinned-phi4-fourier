import SlabHeat3D.Weak213Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots J (k+2)
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "W" => generatorMap213 (k:=k) (M:=M) p a s
variable (hn : 0<n)
local notation "μ" => volume.restrict (Ioc (0:ℝ) B)
local notation "P" => unitRead (M:=M) p zero_le_one a hn B
local notation "F" => clockFunctional (M:=M) p zero_le_one a hn B
local notation "N" => (n:ℝ)

theorem unit_bound213 (r : ℝ) (v : H) :
    ‖P r v‖≤√(1/V/(N+1))*‖v‖ := by
  have h := unit_read_power p zero_le_one a hn B r v
  rw [show ‖v‖^2/V/(N+1)=1/V/(N+1)*‖v‖^2 by ring] at h
  have t := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul
    (by have : 0<V := slab_volume_pos; positivity : 0≤1/V/(N+1)),
    Real.sqrt_sq (norm_nonneg _)] at t
  exact t

theorem unit_mem213 {d : ℝ → H} (m : MemLp d 2 μ) :
    MemLp (fun t => P t (d t)) 2 μ := by
  have c : Continuous (fun q : H × ℝ => P q.2 q.1) := by
    have nz : N≠0 := by exact_mod_cast hn.ne'
    have v := (clock_functional_cont (M:=M) p zero_le_one a hn B).const_smul N⁻¹
    simp_rw [clock_functional_eq p zero_le_one a hn,unit_read_scale p zero_le_one a hn,
      inv_smul_smul₀ nz] at v
    exact v
  have y : AEStronglyMeasurable (id : ℝ → ℝ) μ := measurable_id.aestronglyMeasurable
  have b := c.comp_aestronglyMeasurable (m.aestronglyMeasurable.prodMk y)
  exact (m.norm.const_mul (√(1/V/(N+1)))).mono' b
    (ae_of_all _ fun t => unit_bound213 p a hn t (d t))

theorem clock_prod213 {d : ℝ → H} (m : MemLp d 2 μ) :
    Integrable (fun q : ℝ × ℝ => F q.1 (d q.2)) (Measure.prod μ μ) := by
  have u : AEStronglyMeasurable (d ∘ Prod.snd) (Measure.prod μ μ) :=
    m.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have v := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp_aestronglyMeasurable
    (u.prodMk measurable_fst.aestronglyMeasurable)
  apply (((m.norm.integrable (by norm_num)).const_mul (N*√(1/V/(N+1)))).comp_snd μ).mono' v
  filter_upwards with q
  rw [clock_functional_eq,unit_read_scale p zero_le_one a hn,norm_smul,Real.norm_of_nonneg
    (Nat.cast_nonneg n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (unit_bound213 p a hn _ _) (Nat.cast_nonneg n)

/-- The fixed-coefficient instance of (212) on any final subinterval. -/
theorem end_interval213 {t : ℝ} (ht : t≤B) (x : X) :
    (∫ r in t..B,F r (W x))=P t (Z x)-P B (Z x) := by
  have c (v : H) : Continuous (fun r => F r v) := by
    have b : Continuous (fun r : ℝ => (v,r)) := continuous_const.prodMk continuous_id
    have t := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp b
    exact t
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun r => F r (Z x)) (f':=fun r => (-N) • F r (W x)) ht (c (Z x)).continuousOn
    (fun r hr => clock_fixed_derivative (B:=B) p zero_le_one a hn (on_generator213 p a s x) hr.2)
    (((c (W x)).const_smul (-N)).intervalIntegrable t B)
  dsimp only at e
  rw [intervalIntegral.integral_smul,clock_functional_eq p zero_le_one a hn B B,clock_functional_eq p zero_le_one a hn B t,
    unit_read_scale p zero_le_one a hn,unit_read_scale p zero_le_one a hn,
    ←smul_sub,neg_smul,←smul_neg] at e
  have nz : N≠0 := by exact_mod_cast hn.ne'
  have b := congrArg (fun z : ℂ => N⁻¹ • z) e
  simp only [inv_smul_smul₀ nz] at b
  exact neg_eq_iff_eq_neg.mp b |>.trans (neg_sub _ _)

end
end SlabHeat3D.EulerSum
