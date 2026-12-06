import SlabHeat3D.TangentDuhamel
import SlabHeat3D.LegIteration
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M

def freeColumn (V : VType) (b : I) (t : ℝ) (i : I) := qpLeg V t i b

theorem column_cont (V : VType) (b : I) : Continuous (freeColumn V b) :=
  continuous_pi fun i => qp_continuous V i b

def firstInsertion (V : VType) (a : ℝ → Field n M) (b : I) :=
  legStep (ppLeg V) a (freeColumn V b)

def secondInsertion (V : VType) (a : ℝ → Field n M) (b : I) :=
  legStep (ppLeg V) a (legStep (qpLeg V) a (freeColumn V b))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)

def actualRate (z : Ω) := fieldRate ε C₀ (actualField ν g ε z)

def deeperReturn (z : Ω) (b : I) (T : ℝ≥0) :=
  let a := actualRate hν hg he hs z
  let Y := fun r => (tangentPath hν hg he z b T r).1
  legStep (ppLeg U) a (legStep (qpLeg U) a (legStep (qpLeg U) a Y))

theorem actual_rate_cont (z : Ω) : Continuous (actualRate hν hg he hs z) :=
  rate_cont (actual_field_cont hν hg he z) ε C₀

theorem tangent_legs (z : Ω) (b : I) {t : ℝ} (ht : t∈Icc 0 (T:ℝ)) (d : I) :
    let Y := tangentPath hν hg he z b T
    let a := actualRate hν hg he hs z
    (Y t).1 d=qpLeg U t d b+legStep (qpLeg U) a (fun r => (Y r).1) t d ∧
    (Y t).2 d=ppLeg U t d b+legStep (ppLeg U) a (fun r => (Y r).1) t d := by
  intro Y a
  obtain ⟨q,p⟩ := convolution_read U d (tangent_source_cont hν hg he hs z b T) t
  have c := actual_rate_cont hν hg he hs z
  have e := (tangent_path_continuous hν hg he z b T).fst
  have k : Y t=_ := tangent_duhamel hν hg he hs z b ht
  rw [k,←leg_step_sum (qp_continuous U) c e,←leg_step_sum (pp_continuous U) c e]
  exact ⟨congrArg (qpLeg U t d b+·) q,congrArg (ppLeg U t d b+·) p⟩

theorem momentum_iteration (z : Ω) (d b : I) {t : ℝ} (ht : t∈Icc 0 (T:ℝ)) :
    let a := actualRate hν hg he hs z
    momentumJ ν g ε t d b z=ppLeg U t d b+firstInsertion U a b t d+
      secondInsertion U a b t d+deeperReturn hν hg he hs z b T t d := by
  intro a
  let Y := tangentPath hν hg he z b T
  have k : EqOn (fun r => (Y r).1)
      (freeColumn U b+legStep (qpLeg U) a (fun r => (Y r).1)) (Icc 0 (T:ℝ)) :=
    fun _ h => funext fun i => (tangent_legs hν hg he hs z b h i).1
  have e := iterate_tangent (pp_continuous U) (qp_continuous U)
    (actual_rate_cont hν hg he hs z) (column_cont U b)
    (tangent_path_continuous hν hg he z b T).fst k ht
  have j : momentumJ ν g ε t d b z=(Y t).2 d := by
    have v := (momentum_read_derivatives hν hg he (⟨t,ht⟩ : H) z d b).1
    exact v.trans (congrArg (fun x : Phase n M => x.2 d)
      (extend_record_at _ (⟨t,ht⟩ : H)).symm)
  rw [j,(tangent_legs hν hg he hs z b ht d).2,congrFun e d]
  simp only [Pi.add_apply,firstInsertion,secondInsertion,deeperReturn,add_assoc]
  rfl


end
end SlabHeat3D
