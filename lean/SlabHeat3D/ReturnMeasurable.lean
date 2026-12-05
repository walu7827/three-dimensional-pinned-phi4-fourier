import SlabHeat3D.ReturnSourceBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
open ProbabilityTheory

omit [NeZero M] in
theorem return_matrix_measurable (s : Set ℝ) (A : ℝ → Quad)
    (c : ∀ a b,Continuous (fun t => A t a b)) (a b : J) :
    Measurable (fun η : ℝ => integratedHessian s A (η/n) a b) := by
  have h : Continuous (fun z : ℝ × ℝ => portPhase (z.1/n) z.2*A z.2 a b) := by
    apply Continuous.mul _ ((c a b).comp continuous_snd)
    unfold portPhase
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict s)).measurable

theorem return_input_measurable {A : ℝ → Quad} (sym : ∀ η a b,A η a b=A η b a)
    (m : ∀ a b,Measurable (fun η => A η a b)) (i : I) :
    Measurable (fun η => forceDiagonal W (energyAppellTensor W ρ (halfSlots (A η))) i) := by
  simp_rw [fun η => force_diagonal_read hν he hs (sym η)]
  unfold forcePair cPair
  fun_prop

theorem return_diagonal_measurable {d : ℝ → I → ℂ} (m : ∀ i,Measurable (fun η => d η i))
    (T : ℝ) (l : I) :
    Measurable (fun η => returnDiagonal W (d η) T (η/n) l) := by
  have a (i) : Continuous (fun t => returnPosition W t i l) :=
    continuous_iff_continuousAt.mpr fun t => (return_position_deriv hν he hs t i l).continuousAt
  have b (i) := qp_continuous W i l
  have h : Measurable (fun z : ℝ × ℝ => portPhase (z.1/n) z.2*returnRate W (d z.1) l z.2) := by
    simp_rw [return_rate_value]
    unfold portPhase
    have p (i) : Measurable (fun z : ℝ × ℝ => d z.1 i) := (m i).comp measurable_fst
    have q (i) : Measurable (fun z : ℝ × ℝ => returnPosition W z.2 i l) := (a i).measurable.comp measurable_snd
    have r (i) : Measurable (fun z : ℝ × ℝ => qpLeg W z.2 i l) := (b i).measurable.comp measurable_snd
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable

theorem return_read_measurable {d : ℝ → I → ℂ} (m : ∀ i,Measurable (fun η => d η i))
    (T : ℝ) :
    Measurable (fun η => returnRead W ν ε T (η/n) (d η)) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have h : Measurable (fun z : (ℝ × Ph) × ℝ =>
      (trueSource ν 1 ε z.2 z.1.2:ℂ)*portPhase (z.1.1/n) z.2) := by
    refine (Complex.continuous_ofReal.measurable.comp
      ((transition_source_measurable hν unitSpring he).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul ?_
    unfold portPhase
    fun_prop
  have a : Measurable (fun z : ℝ × Ph => oscillatorySource ν 1 ε T (z.1/n) z.2) :=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable
  have b : Measurable (fun z : ℝ × Ph =>
      energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (returnDiagonal W (d z.1) T (z.1/n))))
        (momentumReverse z.2)) := by
    simp_rw [return_site_wick hν he hs]
    refine Finset.measurable_fun_sum _ fun i _ => ((return_diagonal_measurable hν he hs m T i).comp
      measurable_fst).mul ?_
    simp only [momentumReverse]
    fun_prop
  exact (((a.mul b).stronglyMeasurable.integral_prod_right' (ν:=G)).measurable).div_const _

end
end SlabHeat3D
