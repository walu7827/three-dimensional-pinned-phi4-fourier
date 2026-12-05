import SlabHeat3D.WickReadClock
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
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε

local notation "H" => harmonicTransition W
local notation "T" => (fun {d : ℕ} (a : Fin d → J) (x : Ph) => (energyAppell W ρ a x:ℂ))
variable (hn : 0<n)

/-- Continuity up to both ends of the Duhamel simplex. R may itself
contain another propagation with a varying nonnegative time. -/
theorem harmonic_read_continuous {E : Type*} [TopologicalSpace E] {s : Set E} {u : E → ℝ}
    (hu : ContinuousOn u s) (hpos : ∀ x ∈ s,0≤u x) {R : E → (Ph → ℂ) → ℂ}
    (hr : ∀ x ∈ s,ReadsPolys k (R x))
    (hc : ∀ f ∈ phasePolys n M k,ContinuousOn (fun x => R x f) s)
    {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    ContinuousOn (fun x => R x (H (u x) f)) s := by
  refine wick_poly_induction hν he hs
    (p:=fun g => ContinuousOn (fun x => R x (H (u x) g)) s) ?_ ?_ ?_ hf
  · intro a b ha hb ca cb
    refine (ca.add cb).congr fun x hx => ?_
    exact ((hr x hx).harmonic hν he hs (hpos x hx)).add ha hb
  · intro z a ha ca
    refine ((continuousOn_const (c:=z)).mul ca).congr fun x hx => ?_
    exact ((hr x hx).harmonic hν he hs (hpos x hx)).scale ha z
  · intro d hd K
    have c (a : Fin d → J) : Continuous (fun t => propagateSlots W t K a) :=
      continuous_iff_continuousAt.mpr fun t => (propagate_label_deriv W K a t).continuousAt
    refine (continuousOn_finset_sum univ (fun a _ => ((c a).comp_continuousOn hu).mul
      (hc (T a) (phase_polys_mono hd (energy_appell_subset_poly W ρ a univ (by simp)))))).congr ?_
    exact fun x hx => wick_read_clock hν he hs hd (hr x hx) K (hpos x hx)

theorem harmonic_initial_poly {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) : H 0 f=f := by
  refine wick_poly_induction hν he hs (p:=fun g => H 0 g=g) ?_ ?_ ?_ hf
  · intro a b ha hb ea eb
    rw [harmonic_add_poly hν he hs le_rfl ha hb,ea,eb]
  · intro z a _ ea
    rw [harmonic_scale_poly,ea]
  · intro d _ K
    rw [harmonic_wick_transition hν unitSpring he hs le_rfl,propagate_zero]

include hν he hn in
theorem true_read_continuous {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    Continuous (P f) :=
  (reversed_trace hν unitSpring he hn (temperate_complex_mem hν unitSpring he (phase_polys_growth hf)) 0).1

end
end SlabHeat3D
