import SlabHeat3D.ForceGraphs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

theorem covariance_column (t : Bool) (j l : S) :
    energyLeg 1 (if t then Sum.inr j else Sum.inl j) (harmonicVector U (siteLeg l))=
      siteMoment H t false j l := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  let a := energyLeg (1 : Root) (if t then Sum.inr j else Sum.inl j)
  have h := harmonic_linear_parts hν zero_le_one he hs (siteLeg l) a.hasTemperateGrowth
  simp_rw [a.fderiv,integral_const] at h
  simpa [siteMoment,siteField,a,siteLeg,energyLeg] using h.symm

variable {V E : Type*}

variable {L : ℝ} {X : WickDiagram n M (Fin (k+1)) V E}

theorem WickDiagram.Bounded.attachForce (h : X.Bounded L) (r : Fin (k+1)) :
    (X.attachForce r).Bounded L := by
  refine ⟨h.one,?_,?_,fun c j => ?_⟩
  · rintro (_|v) i
    · simpa [WickDiagram.attachForce] using h.one
    · exact h.weight v i
  · rintro (_|e)
    · exact h.column (fun _ => true) r
    · exact h.matrix e
  · exact h.column (fun _ => c j) (pairedTail r j)

theorem WickDiagram.Bounded.position {Y : WickDiagram n M (Fin k) V E}
    (h : Y.Bounded L) (v : V) : (Y.position v).Bounded L := by
  refine ⟨h.one,h.weight,h.matrix,fun c j => ?_⟩
  cases j using Fin.cases with
  | zero =>
    cases t : c 0
    · apply le_trans _ h.one
      apply energy_op_bound _ zero_le_one
      intro w
      simp [WickDiagram.column,WickDiagram.position,t]
    · apply le_trans _ (zero_le_one.trans h.one)
      rw [show (Y.position v).column c 0=(fun _ _ => 0) by
        funext a b; simp [WickDiagram.column,WickDiagram.position,t]]
      exact op_zero
  | succ j =>
    simpa [WickDiagram.column,WickDiagram.position,slotCons] using h.column (fun _ => c j.succ) j

def linkCost (ν L : ℝ) := max L (L*(1+1/ν)^2+L*(1+1/ν)^2)

theorem WickDiagram.Bounded.link (h : X.Bounded L) (r : Fin (k+1)) (v : V) :
    (X.link r v U).Bounded (linkCost ν L) := by
  have b : L≤linkCost ν L := le_max_left _ _
  refine ⟨h.one.trans b,fun u i => (h.weight u i).trans b,?_,
    fun c j => (h.column (fun _ => c j) (pairedTail r j)).trans b⟩
  rintro (_|e)
  · apply le_trans _ (le_max_right _ _)
    have a (t : Bool) := op_product (h.column (fun _ => t) r)
      (site_reference_op hν he hs t false)
    have e := op_add_bound (a false) (a true)
    simp_rw [←covariance_column hν he hs] at e
    simpa only [WickDiagram.link,Option.elim,Fintype.sum_sum_type] using e
  · exact (h.matrix e).trans b

end
end SlabHeat3D.EulerSum
