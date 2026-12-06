import SlabHeat3D.Return42Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "q" => fun (W : Root) (i : S) => energyTestRow W (siteTestRow i)
local notation "basis" => fun (b : J) => (Pi.single b 1 : J → ℝ)
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

/-- The original outer integral of (122), including the source with
the full terminal time and the bilinear momentum reversal. -/
def read42 (W : Root) (ν ε T ξ : ℝ) (d : S → ℂ) :=
  ∫ t in Ioc 0 T,portPhase ξ t*sourceRead ν 1 ε T ξ (output42 W d t)

/-- The integrated fourth part is exactly what is left from this
input in (119) after the second projection already treated in (115). -/
theorem clock42_split (d : S → ℂ) (T ξ : ℝ) :
    returnClock U C₀ T ξ (fourthWick U (returnInputMatrix U d))-
      fourthWick U (returnSiteMatrix U (returnDiagonal U d T ξ))=
      fourthInput U (returnHessian U (returnInputMatrix U d) T ξ) := by
  unfold fourthWick
  rw [return_clock_two hν he hs,←funext (return_diagonal_read hν he hs d T ξ)]
  exact return_force_split hν he hs
    (return_hessian_sym (return_site_sym U (fun i => -3*d i)) U T ξ)

theorem output42_integral (d : S → ℂ) (T ξ : ℝ) {r : (Ph → ℂ) → ℂ} (hr : ReadsPolys 4 r) :
    IntegrableOn (fun t => portPhase ξ t*r (output42 U d t)) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T,portPhase ξ t*r (output42 U d t))=
      r (fourthInput U (returnHessian U (returnInputMatrix U d) T ξ)) := by
  let z := fun l b => r (fun x => (returnFourth U (q U l) (basis b) x:ℂ))
  let f := fun l b t => portPhase ξ t*(-hessian42 U d t (.inr l) b*z l b)
  have m (l b) : IntegrableOn (f l b) (Ioc 0 T) :=
    ((phase_cont ξ).mul ((transport_cont U (returnInputMatrix U d) (.inr l) b).neg.mul
      (continuous_const (y:=z l b)))).integrableOn_Ioc
  have e (t) : portPhase ξ t*r (output42 U d t)=∑ l,∑ b,f l b t := by
    rw [output42,fourth_input_read hν he hs _ hr]
    simp only [mul_sum,f,z]
  simp_rw [e]
  have a (l) := integrable_finset_sum univ (fun b _ => m l b)
  refine ⟨integrable_finset_sum _ (fun l _ => a l),?_⟩
  rw [integral_finset_sum _ (fun l _ => a l),fourth_input_read hν he hs _ hr]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finset_sum _ (fun b _ => m l b)]
  refine sum_congr rfl fun b _ => ?_
  simp only [f,z,hessian42,returnHessian,integratedHessian,←mul_assoc,mul_neg,integral_mul_const,
    integral_neg]

theorem read42_clock (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) (d : S → ℂ) :
    read42 U ν ε T ξ d=
      sourceRead ν 1 ε T ξ (returnClock U C₀ T ξ (fourthWick U (returnInputMatrix U d))-
        fourthWick U (returnSiteMatrix U (returnDiagonal U d T ξ))) := by
  rw [clock42_split hν he hs]
  exact (output42_integral hν he hs d T ξ (oscillatory_reads hν he hn ht ξ)).2

end
end SlabHeat3D.EulerSum
