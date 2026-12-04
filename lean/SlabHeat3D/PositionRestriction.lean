import SlabHeat3D.PositionGram
import SlabHeat3D.GibbsProduct
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem parity_pullback {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {d : ℕ} {f : E → ℝ}
    (h : ParityPolynomial E d f) (L : B →L[ℝ] E) : ParityPolynomial B d (fun x => f (L x)) := by
  induction h with
  | const => exact .const _
  | zero => exact .zero _
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | pad _ a => exact a.pad
  | factor l _ a => exact a.factor (l.comp L)

open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M
local notation "Y" => gradeValue hν hg he
local notation "F" => gramDefect hν hg he
local notation "Conf" => Field n M
local notation "CP" => ParityPolynomial (Field n M)
local notation "μq" => slabPositions n M ν g ε

theorem momentum_constant {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f)
    (z : ∀ i x,momentumD i f x=0) (x : Ph) : f x=f (x.1,0) := by
  have e : ((0,x.2) : Ph)=∑ i,x.2 i • momentumDirection i := by
    apply Prod.ext
    · simp [Prod.fst_sum,momentumDirection]
    · funext j
      simp [Prod.snd_sum,Finset.sum_apply,momentumDirection,Pi.single_apply,mul_ite]
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => f (x.1,t • x.2)) 0 s := by
    have r : HasDerivAt (fun t : ℝ => (x.1,t • x.2)) (0,x.2) s := by
      simpa using (hasDerivAt_const s x.1).prodMk ((hasDerivAt_id' s).smul_const x.2)
    have w := ((hf.1.differentiable (by simp) (x.1,s • x.2)).hasFDerivAt).comp_hasDerivAt s r
    have k : fderiv ℝ f (x.1,s • x.2) (0,x.2)=0 := by
      rw [e,map_sum]
      simp only [map_smul,show ∀ i,fderiv ℝ f (x.1,s • x.2) (momentumDirection i)=0 from
        fun i => z i _,smul_zero,Finset.sum_const_zero]
    rw [k] at w
    exact w
  simpa using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) 1 0

theorem pure_position_raw (U : Matrix I I ℝ) {a : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (pa : PositionOnly a) (x : Ph) :
    energySlots U a x=energySlots U a (x.1,0) := by
  apply momentum_constant (energy_slots_degree U a).temperate _ x
  intro i y
  have k : momentumSlice i a=0 := position_slice_zero pa i
  rw [momentum_slice_energy U i ha,k]
  simp [energySlots,slotEval,slotPair]

include hν hg he in
theorem position_expectation {f : Conf → ℝ} (hf : Continuous f) :
    (∫ x : Ph,f x.1 ∂G)=∫ q,f q ∂μq := by
  rw [←(original_position_projection (n:=n) (M:=M) hν hg he).map_eq,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]


end
end SlabHeat3D
