import SlabHeat3D.TriangleGenerator
import SlabHeat3D.GeneratorPair
import SlabHeat3D.GradeVectors
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "TG" => Function.HasTemperateGrowth

local notation "Θ" => momentumReverse (n:=n) (M:=M)
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

/-- The full nonlinear source S_eta in R13 (110), with ξ = η/n. -/
def oscillatorySource (ν g ε T ξ : ℝ) (x : Ph) :=
  ∫ t in Ioc (0:ℝ) T,(trueSource ν g ε t x:ℂ)*portPhase ξ t

/-- Bilinear bracket with S_eta. The volume and the reversal belong
to the physical bracket, with no complex conjugation. -/
def sourceRead (ν g ε T ξ : ℝ) (f : Ph → ℂ) :=
  (∫ x,oscillatorySource ν g ε T ξ x*f (momentumReverse x) ∂gibbs n M ν g ε) /
    (slabVolume n M:ℂ)

theorem phase_cont (ξ : ℝ) : Continuous (portPhase ξ) :=
  continuous_iff_continuousAt.mpr fun t => (port_phase_deriv ξ t).continuousAt

include hν hg he in
theorem temperate_complex_mem {f : Ph → ℂ} (hf : TG f) : MemLp f 2 γ :=
  complex_from_parts (physical_trial_L2 hν hg he (Complex.reCLM.hasTemperateGrowth.comp hf))
    (physical_trial_L2 hν hg he (Complex.imCLM.hasTemperateGrowth.comp hf))

include hν hg he hn
theorem oscillatory_source_power (ht : 0≤T) :
    MemLp (oscillatorySource (n:=n) (M:=M) ν g ε T ξ) 2 γ ∧
    (∫ x,‖oscillatorySource ν g ε T ξ x‖^2 ∂γ)≤area M*T := by
  have w : MemLp (portPhase ξ) 2 (volume.restrict (Ioc 0 T)) := by
    rw [memLp_two_iff_integrable_sq_norm (phase_cont ξ).aestronglyMeasurable]
    simp only [port_phase_unit,one_pow]
    exact integrable_const _
  obtain ⟨a,b⟩ := complex_weighted_source (M:=M) hν hg he hn le_rfl w
  refine ⟨a,b.trans_eq ?_⟩
  simp [port_phase_unit,Real.volume_real_Ioc,ht]

local notation "F" => sourceRead (n:=n) (M:=M) ν g ε T ξ

theorem source_read_bound (ht : 0≤T) {f : Ph → ℂ} (hf : MemLp f 2 γ) :
    ‖F f‖≤Real.sqrt (T/((n:ℝ)+1))*Real.sqrt (testPower ν g ε f) := by
  obtain ⟨m,b⟩ := oscillatory_source_power (M:=M) hν hg he hn ξ ht
  have p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  have j := hf.comp_measurePreserving p
  have e : (∫ x,‖(f ∘ Θ) x‖^2 ∂γ)=∫ x,‖f x‖^2 ∂γ :=
    p.hasLaw.integral_comp (hf.aestronglyMeasurable.norm.pow 2)
  have a := integral_mul_norm_le_Lp_mul_Lq (μ:=γ) Real.HolderConjugate.two_two
    (f:=oscillatorySource ν g ε T ξ) (g:=f ∘ Θ) (by simpa using m) (by simpa using j)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,e] at a
  have vp := slab_volume_pos (n:=n) (M:=M)
  have ap : 0<area M := by have := NeZero.pos M; unfold area; positivity
  rw [sourceRead,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp]
  apply (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (by simpa only [norm_mul,Function.comp_apply] using a)) vp.le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt b) (Real.sqrt_nonneg _)) vp.le).trans_eq
  have fp : 0≤∫ x,‖f x‖^2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  rw [testPower,←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity),
    show Real.sqrt (area M*T*(∫ x,‖f x‖^2 ∂γ))/V=
      Real.sqrt (area M*T*(∫ x,‖f x‖^2 ∂γ)/V^2) by
        rw [Real.sqrt_div (by positivity),Real.sqrt_sq vp.le] ]
  congr 1
  unfold slabVolume
  field_simp

theorem source_read_sub (ht : 0≤T) {f u : Ph → ℂ} (hf : MemLp f 2 γ) (hu : MemLp u 2 γ) :
    F (f-u)=F f-F u := by
  have m := (oscillatory_source_power (M:=M) hν hg he hn ξ ht).1
  have p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  simp only [sourceRead,Pi.sub_apply,mul_sub]
  rw [←sub_div]
  exact congrArg (fun z : ℂ => z/(V:ℂ)) (integral_sub
    (m.integrable_mul (hf.comp_measurePreserving p)) (m.integrable_mul (hu.comp_measurePreserving p)))

omit hν hg he hn in
theorem source_read_smul (T ξ : ℝ) (a : ℂ) (f : Ph → ℂ) :
    sourceRead ν g ε T ξ (a • f)=a*sourceRead ν g ε T ξ f := by
  simp only [sourceRead,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,integral_const_mul,mul_div_assoc]

end
end SlabHeat3D
