import SlabHeat3D.ShortSourceSlope
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (X : ∀ i,(a i).Input n M)
local notation "K₀" => univ.sup (fun i => DiagramShape.degree (a i))
local notation "F" => diagramSum a X U

theorem diagram_at_zero : harmonicTransition U 0 F=F := by
  rw [sum_transition hν he hs a X le_rfl]
  funext x
  unfold diagramSum
  apply sum_congr rfl
  intro i _
  rw [diagram_inverse_chart hν he hs (X i),
    harmonic_wick_transition hν zero_le_one he hs le_rfl,propagate_zero]

theorem diagram_read_sum {r : (Ph → ℂ) → ℂ} (hr : ReadsPolys K₀ r)
    {t : ℝ} (ht : 0≤t) :
    r (harmonicTransition U t F)=∑ i,r (harmonicTransition U t ((X i).test U)) := by
  have m (i) : harmonicTransition U t ((X i).test U) ∈ phasePolys n M K₀ := by
    rw [diagram_transition hν he hs (X i) ht]
    exact phase_polys_mono (le_sup (f:=fun j => (a j).degree) (mem_univ i))
      (wick_tensor_mem _ _ _)
  rw [sum_transition hν he hs a X ht]
  simpa only [one_smul,one_mul,←sum_apply] using hr.sum univ (fun _ => 1) m

variable (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
include hn ht

/-- Differentiate the actual read, including the right derivative at
zero. Only the finite harmonic coefficients depend on the moving time. -/
theorem diagram_source_derivative {t : ℝ} (p : 0≤t) :
    HasDerivWithinAt (fun s => sourceRead ν 1 ε T ξ (harmonicTransition U s F))
      (sourceSlope C₀ ν ε T ξ (harmonicTransition U t F)) (Ici 0) t := by
  have d (i) : HasDerivWithinAt
      (fun s => sourceRead ν 1 ε T ξ (harmonicTransition U s ((X i).test U)))
      (sourceSlope C₀ ν ε T ξ (harmonicTransition U t ((X i).test U))) (Ici 0) t := by
    rw [diagram_inverse_chart hν he hs (X i)]
    exact tensor_source_derivative hν he hs hn ht ξ _ p
  have e (s) (q : 0≤s) := diagram_read_sum hν he hs a X (oscillatory_reads (M:=M) hν he hn ht ξ) q
  rw [diagram_read_sum hν he hs a X (slope_reads hν he hn ht ξ C₀) p]
  exact (HasDerivWithinAt.fun_sum (fun i _ => d i)).congr e (e t p)

end
end SlabHeat3D.EulerSum
