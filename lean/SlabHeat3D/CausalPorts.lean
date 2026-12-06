import SlabHeat3D.ObservedDuhamel
import SlabHeat3D.CausalMinkowski
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

/-- Apply (44) to an impulse injected at s. Only the remaining time
interval contributes. There is no factor depending on its duration. -/
theorem causal_port_bound (x : E → ℂ) {s T : ℝ} (hsT : s≤T) :
    Real.sqrt (∫ t in Set.Icc s T,
      cLength (fun o => slabEvolution A (t-s) x (faceIndex o))^2)≤
      Real.sqrt (1/2)*cLength x := by
  let f := fun t => cLength (fun o => slabEvolution A t x (faceIndex o))^2
  have a := slab_evolution_ports hν he hs x
  have e : (∫ t in Set.Icc s T,f (t-s))=∫ t in Set.Ioc 0 (T-s),f t := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hsT,
      intervalIntegral.integral_comp_sub_right,sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hsT)]
  change Real.sqrt (∫ t in Set.Icc s T,f (t-s))≤_
  rw [e]
  have u : (∫ t in Set.Ioc 0 (T-s),f t)≤∫ t in Set.Ioi 0,f t :=
    setIntegral_mono_set a.1 (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => h.1)
  exact (Real.sqrt_le_sqrt (u.trans a.2)).trans_eq (Real.sqrt_mul (by norm_num) _)

variable {y f : ℝ → SlabCoord (Site n M) → ℂ}

theorem ports_duhamel_bound (v : E → ℂ) (cf : Continuous f)
    (dy : ∀ t i,HasDerivAt (fun a => y a i)
      ((complexStiffness (energyDriftMatrix A) *ᵥ y t) i+f t i) t)
    {T : ℝ} (hT : 0≤T) :
    Real.sqrt (∫ t in Set.Icc 0 T,
      cLength (fun o => slabEvolution A t v (faceIndex o)-y t (faceIndex o))^2)≤
      Real.sqrt (1/2)*(cLength (v-y 0)+∫ s in Set.Icc 0 T,cLength (f s)) := by
  let x := fun t => cLength (fun o => slabEvolution A t v (faceIndex o)-y t (faceIndex o))
  let a := fun t => cLength (fun o => slabEvolution A t (v-y 0) (faceIndex o))
  let b := fun s => Real.sqrt (1/2)*cLength (f s)
  let k := fun t s => cLength (fun o => slabEvolution A (t-s) (f s) (faceIndex o))
  have cy (i : E) : Continuous (fun t => y t i) :=
    continuous_iff_continuousAt.mpr fun t => (dy t i).continuousAt
  have cx : Continuous x := reading_length_cont fun o =>
    (slab_evolution_cont A continuous_id' continuous_const (faceIndex o)).sub (cy _)
  have ca : Continuous a := reading_length_cont fun o =>
    slab_evolution_cont A continuous_id' continuous_const (faceIndex o)
  have cb : Continuous b := continuous_const.mul (reading_length_cont fun i => (continuous_apply i).comp cf)
  have ck : Continuous (Function.uncurry k) := reading_length_cont fun o =>
    slab_evolution_cont A (continuous_fst.sub continuous_snd) (cf.comp continuous_snd) (faceIndex o)
  rw [mul_add,←integral_const_mul]
  refine causal_minkowski cx ca cb ck (fun _ => coeff_nonneg _) (fun _ => coeff_nonneg _)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (coeff_nonneg _)) (fun _ _ => coeff_nonneg _)
    (fun t ht => observed_duhamel A faceIndex v cf dy ht.1) ?_
    (fun s h => causal_port_bound hν he hs (f s) h.2)
  simpa only [sub_zero] using causal_port_bound hν he hs (v-y 0) hT

end
end SlabHeat3D
