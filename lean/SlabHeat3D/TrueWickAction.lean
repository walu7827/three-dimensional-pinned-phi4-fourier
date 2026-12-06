import SlabHeat3D.WickLegAction
import SlabHeat3D.PolynomialRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "D" => energyDriftMatrix W
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε
local notation "L" => equilibriumAction (n:=n) (M:=M) ν 1 ε
local notation "B" => hartreePerturbation C

local notation "T" => (fun {d : ℕ} (a : Fin d → J) (x : Ph) => (energyAppell W ρ a x:ℂ))
variable (hn : 0<n)

theorem wick_label_poly (a : Fin k → J) : T a ∈ phasePolys n M k :=
  energy_appell_subset_poly W ρ a univ (by simp)

/-- Exact generator split before either time integration in R13 (112). -/
theorem true_wick_action (a : Fin k → J) :
    L (T a)=(∑ h,∑ i,(D (a h) i:ℂ) • T (Function.update a h i))+(ε:ℂ) • B (T a) := by
  funext x
  let f := energyAppell W ρ a
  have hf : TG f := energy_appell_growth _ _ _
  have z : generator ν 1 ε 0 (fun _ : Ph => (0:ℝ)) x=0 := by
    have e (i : I) : momentumD i (fun _ => 0)=(fun _ => 0) := by funext y; simp [momentumD]
    rw [generator_from_slabDrift]
    simp only [e]
    simp
  have d (v : Ph) : fderiv ℝ (T a) x v=(fderiv ℝ f x v:ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ f) x v=_
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hf.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  change (generator ν 1 ε 0 f x:ℂ)+(generator ν 1 ε 0 (fun _ => 0) x:ℂ)*Complex.I=_
  rw [z,wick_drift_split hν he hs hf,wick_leg_action hν he hs]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,hartreePerturbation,d,
    Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]
  rfl

include hn in
theorem true_wick_deriv (a : Fin k → J) {t : ℝ} (ht : 0<t) :
    HasDerivAt (P (T a))
      ((∑ h,∑ i,(D (a h) i:ℂ)*P (T (Function.update a h i)) t)+(ε:ℂ)*P (B (T a)) t) t := by
  apply (true_pair_deriv hν unitSpring he hn (phase_polys_growth (wick_label_poly hν he hs a)) ht).congr_deriv
  rw [true_wick_action hν he hs a,←Fintype.sum_prod_type' (f:=fun h i =>
    (D (a h) i:ℂ) • T (Function.update a h i))]
  let v := fun p : Fin k × J => T (Function.update a p.1 p.2)
  let c := fun p : Fin k × J => (D (a p.1) p.2:ℂ)
  have hv (p) : v p ∈ phasePolys n M (k+2) :=
    phase_polys_mono (by omega : k≤k+2) (wick_label_poly hν he hs _)
  have hb := hartree_perturbation_degree C (wick_label_poly hν he hs a)
  have hr := true_reads (M:=M) (k:=k+2) hν he hn t
  change P ((∑ p,c p • v p)+(ε:ℂ) • B (T a)) t=_
  rw [hr.add (show ∑ p,c p • v p ∈ phasePolys n M (k+2) from Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hv p)))
    (Submodule.smul_mem _ _ hb),hr.scale hb,hr.sum _ c hv,Fintype.sum_prod_type]

end
end SlabHeat3D
