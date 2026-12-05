import SlabHeat3D.ReturnMatrixDecay
import SlabHeat3D.ReturnTailIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ

/-- Both bounds use one constant chosen before the sizes, the entire
input matrix, the time cutoff and the frequency. -/
def ReturnWindow (U : Root) (A : Quad) (T D : ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) T,PairBound (fourthOutput U A t) (D*(1+t)^(-((14:ℝ)/13)))) ∧
  ∀ L : ℝ,0≤L → ∀ ξ : ℝ,PairBound (integratedHessian (Ioc L T) (fourthOutput U A) ξ)
    (13*D*(1+L)^(-((1:ℝ)/13)))

/-- R12 §3 on the actual open board. The tail may be empty. -/
theorem return_crossing_window {ν B R K : ℝ} (hν : 0<ν) (hb : 0≤B) (hr : 0≤R) (k : 0≤K) :
    ∃ E D : ℝ,0<E ∧ 3*E<ν^4 ∧ 0≤D ∧
      ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤R*M →
      ∀ (ε : ℝ) (he : 0≤ε),ε≤E → ∀ (hs : 3*ε<ν^4)
        (A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ),PairBound A K →
        ReturnWindow (hartreeEnergyRoot n M hν zero_le_one he hs) A (B*n) D := by
  obtain ⟨E,C,e,s,c,h⟩ := slab_position_decay hν hb hr
  refine ⟨E,returnMatrixCost ν K C,e,s,return_matrix_cost_nonneg k c,?_⟩
  intro n M _ aspect ε he small hs A a
  let U := hartreeEnergyRoot n M hν zero_le_one he hs
  have point (t : ℝ) (ht : t ∈ Icc (0:ℝ) (B*n)) :
      PairBound (fourthOutput U A t) (returnMatrixCost ν K C*markDecay t) :=
    return_matrix_decay hν he hs k a ht.1 c
      (fun v hv => h n M aspect ε he small hs v hv.1 (hv.2.trans ht.2))
  exact ⟨point,fun L p ξ => return_pair_tail p (return_matrix_cost_nonneg k c)
    (fourth_output_cont U A) (fun t ht => point t ⟨p.trans ht.1.le,ht.2⟩) ξ⟩

end
end SlabHeat3D
