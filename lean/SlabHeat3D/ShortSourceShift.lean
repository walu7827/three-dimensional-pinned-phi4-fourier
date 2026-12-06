import SlabHeat3D.ShortSlopeBound
import SlabHeat3D.DiagramMean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs
local notation "G" => gibbs n M ν 1 ε
local notation "B" => hartreePerturbation C₀

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (X : ∀ i,(a i).Input n M)
local notation "F" => diagramSum a X U

variable (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
local notation "r" => sourceRead (n:=n) (M:=M) ν 1 ε T ξ
include hn ht

/-- Average over harmonic time only. The source in both reads is
the original nonlinear source with the full terminal time T. -/
theorem short_source_shift {R C : ℝ} (hR : 0<R) (hc : 0≤C)
    (h : ∀ t,0≤t →
      let f := harmonicTransition U t F
      MemLp f 2 G ∧ MemLp (B f) 2 G ∧
      Real.sqrt (testPower ν 1 ε f)+Real.sqrt (testPower ν 1 ε (B f))≤C) :
    ‖r F-r (harmonicMean U R F)‖≤R*(shortRate n ε T ξ*C) := by
  let f := fun t => r (harmonicTransition U t F)
  let d := fun t => sourceSlope C₀ ν ε T ξ (harmonicTransition U t F)
  have der (t) (p : t ∈ Ici (0:ℝ)) : HasDerivWithinAt f (d t) (Ici 0) t :=
    diagram_source_derivative hν he hs a X hn ht ξ p
  have b (t) (p : t ∈ Ici (0:ℝ)) : ‖d t‖≤shortRate n ε T ξ*C := by
    obtain ⟨m,k,u⟩ := h t p
    exact source_slope_bound hν he hn ht ξ C₀ _ m k u
  have init : f 0=r F := by unfold f; rw [diagram_at_zero hν he hs]
  obtain ⟨cont,avg⟩ := (diagram_mean_read hν he hs a X hR.le).2 r
    (oscillatory_reads hν he hn ht ξ)
  rw [avg,←timeMean_const hR (r F)]
  apply timeMean_difference hR continuousOn_const cont
  intro t p
  have q := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der b
    (convex_Ici (0:ℝ)) (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici 0 from p.1)
  rw [init,sub_zero,Real.norm_of_nonneg p.1,norm_sub_rev] at q
  exact q.trans ((mul_le_mul_of_nonneg_left p.2
    (mul_nonneg (shortRate_nonneg n he T ξ) hc)).trans_eq (mul_comm _ _))

end
end SlabHeat3D.EulerSum
