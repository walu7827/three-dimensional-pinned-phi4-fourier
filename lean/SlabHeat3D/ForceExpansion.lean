import SlabHeat3D.ForceBranches
import SlabHeat3D.ForceGraphBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Multiply at the marked vertex before summing its site. -/
def cubicGraph (W : Root) (c : Field n M) (Y : WickDiagram n M (Fin k) V E)
    (v : V) (x : Ph) :=
  ∑ f : V → S,((x.1 (f v):ℂ)^3-3*(c (f v):ℂ)*(x.1 (f v):ℂ))*Y.atom W f x

theorem cubic_graph_expansion (Y : WickDiagram n M (Fin k) V E) (v : V) :
    cubicGraph U C₀ Y v=fun x => branch U Y v 3 0 x+3*branch U Y v 2 1 x+
      3*branch U Y v 1 2 x+branch U Y v 0 3 x := by
  funext x
  simp only [cubicGraph,branch,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro f _
  have h := normal_cubic (f v) U (atom_growth Y U f) x
  rw [harmonic_site_variance hν zero_le_one he hs] at h
  exact h

theorem force_empty (X : WickDiagram n M (Fin 0) V E) :
    hartreePerturbation C₀ (X.test U)=fun _ => 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  rw [atom_sum]
  funext x
  apply sum_eq_zero
  intro l _
  change _*wickD (momentumDirection l) (fun y => ∑ f,X.atom U f y) x=0
  rw [wickD_sum _ _ (atom_growth X U)]
  simp only [WickDiagram.atom,row_direction_empty,sum_const_zero,mul_zero]

/-- R14 (120). The minus sign comes from the original generator.
The site sum becomes the new graph vertex. No symmetry of K is used. -/
theorem force_expansion (X : WickDiagram n M (Fin (k+1)) V E) :
    (fun x => -hartreePerturbation C₀ (X.test U) x)=
      fun x => ∑ r,cubicGraph U C₀ (X.attachForce r) none x := by
  rw [atom_sum]
  funext x
  let e : ((Option V → S) ≃ S × (V → S)) := Equiv.piOptionEquivProd
  have t (r : Fin (k+1)) :
      cubicGraph U C₀ (X.attachForce r) none x=∑ l,∑ f : V → S,
        ((x.1 l:ℂ)^3-3*(C₀ l:ℂ)*(x.1 l:ℂ))*
          (X.attachForce r).atom U (fun u => u.elim l f) x := by
    unfold cubicGraph
    rw [←Equiv.sum_comp e.symm,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro f _
    rw [show e.symm (l,f)=(fun u => u.elim l f) by funext u; cases u <;> rfl]
    rfl
  simp_rw [t]
  unfold hartreePerturbation
  rw [sum_comm (s:=univ (α:=Fin (k+1))),←sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  change -(_*wickD (momentumDirection l) (fun y => ∑ f,X.atom U f y) x)=_
  rw [wickD_sum _ _ (atom_growth X U)]
  simp only [atom_force hν he hs,mul_sum,←sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by push_cast; ring

theorem force_sum {ι : Type*} [Fintype ι] (c : Field n M) (p : ι → Ph → ℂ)
    (h : ∀ i,TG (p i)) :
    hartreePerturbation c (fun y => ∑ i,p i y)=fun x => ∑ i,hartreePerturbation c (p i) x := by
  funext x
  unfold hartreePerturbation
  rw [sum_comm (s:=univ (α:=ι))]
  apply sum_congr rfl
  intro l _
  change _*wickD (momentumDirection l) (fun y => ∑ i,p i y) x=_
  rw [wickD_sum _ _ h,mul_sum]
  rfl

end
end SlabHeat3D.EulerSum
