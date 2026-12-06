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
local notation "Mat" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W

local notation "H" => harmonicTransition W
local notation "T" => (fun {d : ℕ} (a : Fin d → J) (x : Ph) => (energyAppell W ρ a x:ℂ))

include hν he hs in
theorem wick_poly_induction {p : (Ph → ℂ) → Prop}
    (ha : ∀ f g,f ∈ phasePolys n M k → g ∈ phasePolys n M k → p f → p g → p (f+g))
    (hz : ∀ z : ℂ,∀ f,f ∈ phasePolys n M k → p f → p (z • f))
    (hw : ∀ d≤k,∀ K : ComplexSlots J d,p (energyAppellTensor W ρ K))
    {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) : p f := by
  let V : Submodule ℂ (Ph → ℂ) := {
    carrier := {g | g ∈ phasePolys n M k ∧ p g}
    zero_mem' := by
      refine ⟨Submodule.zero_mem _,?_⟩
      simpa using hz 0 _ (wick_tensor_mem W ρ (0 : ComplexSlots J k)) (hw k le_rfl 0)
    add_mem' := by
      rintro a b ⟨u,v⟩ ⟨w,y⟩
      exact ⟨Submodule.add_mem _ u w,ha _ _ u w v y⟩
    smul_mem' := by
      rintro z a ⟨u,v⟩
      exact ⟨Submodule.smul_mem _ _ u,hz z _ u v⟩ }
  have e : f ∈ V := wick_span_le hν unitSpring he hs V
    (fun d hd K => ⟨phase_polys_mono hd (wick_tensor_mem _ _ _),hw d hd K⟩) hf
  exact e.2

theorem propagate_label_deriv (V : Mat) (K : ComplexSlots J k) (a : Fin k → J) (s : ℝ) :
    HasDerivAt (fun u => propagateSlots V u K a)
      (∑ h,∑ i,(energyDriftMatrix V i (a h):ℂ)*propagateSlots V s K (Function.update a h i)) s := by
  cases k with
  | zero => simp [propagateSlots,tensorEntry,hasDerivAt_const]
  | succ k => exact hasDerivAt_pi.mp (propagate_deriv V K s) a

theorem wick_read_clock {d : ℕ} (hd : d≤k) {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys k R)
    (K : ComplexSlots J d) {s : ℝ} (h : 0≤s) :
    R (H s (energyAppellTensor W ρ K))=∑ a,propagateSlots W s K a*R (T a) := by
  rw [harmonic_wick_transition hν unitSpring he hs h]
  have e : energyAppellTensor W ρ (propagateSlots W s K)=∑ a,propagateSlots W s K a • T a := by
    funext x
    simp only [energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  exact hr.sum _ _ (fun a => phase_polys_mono hd (energy_appell_subset_poly W ρ a univ (by simp)))

end
end SlabHeat3D
