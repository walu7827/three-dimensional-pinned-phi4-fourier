import SlabHeat3D.Return44Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs
local notation "Pert" => hartreePerturbation C₀

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]

/-- Each remaining contraction removes one old label. This excludes
all other branches of the cubic Wick product from the fourth projection. -/
theorem branch_off_four (Y : WickDiagram n M (Fin k) V E) (p : V) (a b : ℕ)
    (d : k+a≠4+b) (L : ComplexSlots J 4) :
    branch U Y p a b ∈ orthogonalTests H (energyAppellTensor U H L) := by
  induction b generalizing E k with
  | zero =>
    induction a generalizing k with
    | zero =>
      rw [show branch U Y p 0 0=Y.test U from (atom_sum Y U).symm,diagram_inverse_chart hν he hs]
      by_cases e : k≤3
      · exact (harmonic_wick_grade hν zero_le_one he hs (k:=3) L).2
          (phase_polys_mono e (wick_tensor_mem _ _ _))
      cases k with
      | zero => omega
      | succ k =>
        exact return_ortho_swap ((harmonic_wick_grade hν zero_le_one he hs (k:=k) _).2
          (phase_polys_mono (show 4≤k by omega) (wick_tensor_mem _ _ L)))
    | succ a ih =>
      rw [branch_position hν he hs]
      exact ih _ (by omega)
  | succ b ih =>
    cases k with
    | zero =>
      rw [branch_empty hν he hs]
      exact Submodule.zero_mem _
    | succ k =>
      rw [branch_link hν he hs]
      have e : (fun x => ∑ r,branch U (Y.link r p U) p a b x)=
          ∑ r,branch U (Y.link r p U) p a b := by
        funext x
        rw [sum_apply]
      rw [e]
      exact Submodule.sum_mem _ fun r _ => ih (Y.link r p U) (by omega)

theorem single_branch44 (R : Fin 4 → S → J → ℂ) (v : Fin 4) :
    branch U ((rowGraph44 R).attachForce v) none 2 1=
      ∑ w,(graph44 U R v w).test U := by
  rw [branch_link hν he hs _ _ 2 0]
  simp_rw [branch_position hν he hs _ _ 1,branch_position hν he hs _ _ 0]
  funext x
  rw [sum_apply]
  exact sum_congr rfl fun w _ => congrFun (atom_sum (graph44 U R v w) U).symm x

/-- The two force signs cancel. Only the three choices for the one
contracted new position multiply each ordered pair of old labels. -/
theorem output44_normal (A : Quad) {t : ℝ} (ht : 0≤t) (L : ComplexSlots J 4) :
    Pert (harmonicTransition U t (fourthInput U A))-output44 U A t ∈
      orthogonalTests H (energyAppellTensor U H L) := by
  let R := native44 U A t
  have neg (f : Ph → ℂ) : Pert (-f)=(fun x => -Pert f x) := by
    funext x
    simp only [hartreePerturbation,fderiv_neg,ContinuousLinearMap.neg_apply,mul_neg,sum_neg_distrib]
  rw [flowed_input44 hν he hs A ht,neg,force_expansion hν he hs,output44_graph,smul_sum]
  have e : (fun x => ∑ v,cubicGraph U C₀ ((rowGraph44 R).attachForce v) none x)=
      ∑ v,cubicGraph U C₀ ((rowGraph44 R).attachForce v) none := by
    funext x
    rw [sum_apply]
  rw [e,←sum_sub_distrib]
  apply Submodule.sum_mem
  intro v _
  let Y := (rowGraph44 R).attachForce v
  have eq : cubicGraph U C₀ Y none-(3:ℂ) • (∑ w,(graph44 U R v w).test U)=
      branch U Y none 3 0+(3:ℂ) • branch U Y none 1 2+branch U Y none 0 3 := by
    rw [←single_branch44 hν he hs,cubic_graph_expansion hν he hs]
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Y]
    ring
  change cubicGraph U C₀ Y none-(3:ℂ) • (∑ w,(graph44 U R v w).test U) ∈ _
  rw [eq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (branch_off_four hν he hs Y none 3 0 (by decide) L)
    (Submodule.smul_mem _ _ (branch_off_four hν he hs Y none 1 2 (by decide) L)))
    (branch_off_four hν he hs Y none 0 3 (by decide) L)

end
end SlabHeat3D.EulerSum
