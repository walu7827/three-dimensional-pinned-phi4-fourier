import SlabHeat3D.WickTranspose
import SlabHeat3D.IntegratedWickForce
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε

local notation "H" => harmonicTransition W
variable (hn : 0<n)

/-- Linearity needed only on the indicated polynomial space. -/
structure ReadsPolys (d : ℕ) (R : (Ph → ℂ) → ℂ) : Prop where
  add : ∀ {f g}, f ∈ phasePolys n M d → g ∈ phasePolys n M d → R (f+g)=R f+R g
  scale : ∀ {f}, f ∈ phasePolys n M d → ∀ z : ℂ,R (z • f)=z*R f

theorem ReadsPolys.sum {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys k R)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) {f : ι → Ph → ℂ}
    (hf : ∀ i,f i ∈ phasePolys n M k) :
    R (∑ i ∈ s,c i • f i)=∑ i ∈ s,c i*R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have q := hr.scale (Submodule.zero_mem _) 0
    simpa using q
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,hr.add (Submodule.smul_mem _ _ (hf i))
      (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hf j))),ih,hr.scale (hf i)]

include hν he hn in
theorem true_reads (t : ℝ) : ReadsPolys k (fun f => P f t) where
  add := by
    intro f g hf hg
    simpa only [truePair,Pi.add_apply,mul_add] using integral_add
      (true_pair_integrable hν unitSpring he hn (phase_polys_growth hf) t)
      (true_pair_integrable hν unitSpring he hn (phase_polys_growth hg) t)
  scale := by
    intro f _ z
    simp only [truePair,Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,integral_const_mul]

theorem ReadsPolys.force {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys (k+2) R) (c : Field n M) :
    ReadsPolys k (fun f => R (hartreePerturbation c f)) where
  add := by
    intro f g hf hg
    rw [perturbation_add (phase_polys_growth hf) (phase_polys_growth hg),
      hr.add (hartree_perturbation_degree _ hf) (hartree_perturbation_degree _ hg)]
  scale := by
    intro f hf z
    rw [perturbation_smul (phase_polys_growth hf),hr.scale (hartree_perturbation_degree _ hf)]

theorem harmonic_add_poly {s : ℝ} (h : 0≤s) {f g : Ph → ℂ}
    (hf : f ∈ phasePolys n M k) (hg : g ∈ phasePolys n M k) :
    H s (f+g)=H s f+H s g :=
  funext fun x => integral_add ((harmonic_transition_lower hν unitSpring he hs h hf).1 x)
    ((harmonic_transition_lower hν unitSpring he hs h hg).1 x)

theorem harmonic_scale_poly (s : ℝ) (f : Ph → ℂ) (z : ℂ) :
    H s (z • f)=z • H s f :=
  funext fun _ => integral_const_mul _ _

theorem ReadsPolys.harmonic {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys k R)
    {s : ℝ} (h : 0≤s) : ReadsPolys k (fun f => R (H s f)) where
  add := by
    intro f g hf hg
    rw [harmonic_add_poly hν he hs h hf hg,hr.add
      (harmonic_transition_lower hν unitSpring he hs h hf).2
      (harmonic_transition_lower hν unitSpring he hs h hg).2]
  scale := by
    intro f hf z
    rw [harmonic_scale_poly,hr.scale (harmonic_transition_lower hν unitSpring he hs h hf).2]

end
end SlabHeat3D
