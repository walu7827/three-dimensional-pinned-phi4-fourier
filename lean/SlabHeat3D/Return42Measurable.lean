import SlabHeat3D.Return42Clock
import SlabHeat3D.ReturnMeasurable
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
local notation "G" => gibbs n M ν 1 ε

include hν he in
theorem fixed42_measurable (T : ℝ) {f : Ph → ℂ} (c : Continuous f) :
    Measurable (fun η : ℝ => sourceRead ν 1 ε T (η/n) f) := by
  letI := gibbs_probability (n:=n) (M:=M) hν zero_le_one he
  have a : Measurable (fun z : (ℝ × Ph) × ℝ =>
      (trueSource ν 1 ε z.2 z.1.2:ℂ)*portPhase (z.1.1/n) z.2) := by
    refine (Complex.continuous_ofReal.measurable.comp
      ((transition_source_measurable hν zero_le_one he).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul ?_
    unfold portPhase
    fun_prop
  have b : Measurable (fun z : ℝ × Ph => oscillatorySource ν 1 ε T (z.1/n) z.2) :=
    (a.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable
  have r : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  exact (((b.mul ((c.comp r).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=G)).measurable).div_const _

theorem read42_measurable (hn : 0<n) {T : ℝ} (ht : 0≤T)
    {d : ℝ → S → ℂ} (m : ∀ i,Measurable (fun η => d η i)) :
    Measurable (fun η : ℝ => read42 U ν ε T (η/n) (d η)) := by
  have e (η t) : sourceRead ν 1 ε T (η/n) (output42 U (d η) t)=
      ∑ l,∑ b,-hessian42 U (d η) t (.inr l) b*
        sourceRead ν 1 ε T (η/n) (fun x => (returnFourth U (q U l) (basis b) x:ℂ)) :=
    fourth_input_read hν he hs _ (oscillatory_reads hν he hn ht _)
  have a : Measurable (fun z : ℝ × ℝ =>
      portPhase (z.1/n) z.2*sourceRead ν 1 ε T (z.1/n) (output42 U (d z.1) z.2)) := by
    apply Measurable.mul
    · unfold portPhase
      fun_prop
    simp_rw [e,hessian42_entry]
    refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun b _ =>
      Measurable.mul ?_ ((fixed42_measurable hν he T
        (phase_polys_growth (fourth_row_poly hν he hs _ _)).1.continuous).comp measurable_fst)
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have v (j : J) : Measurable (fun z : ℝ × ℝ => (oneCoefficientFlow U z.2 (q U i) j:ℂ)) := by
      simp_rw [←coefficient_entry_apply]
      have h := coefficient_cont U
      fun_prop
    exact ((measurable_const.mul ((m i).comp measurable_fst)).mul (v _)).mul (v _)
  exact (a.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable

end
end SlabHeat3D.EulerSum
