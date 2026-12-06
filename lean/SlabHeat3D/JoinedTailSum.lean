import SlabHeat3D.JoinedTailGraph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (X : WickDiagram n M (Fin k) V E) (v : V)

def WickDiagram.siteWeight (f : V → S) :=
  (∏ u,X.weight u (f u))*(∏ e,X.matrix e (f (X.a e)) (f (X.d e)))

def WickDiagram.siteTensor (f : V → S) (b : Fin k → J) :=
  X.siteWeight f*∏ j,X.row j (f (X.r j)) (b j)

/-- The unsymmetrized T_l in R14 §2, retaining the common base
site even when the three specified rows have different offsets. -/
def WickDiagram.baseTensor (l : S) (b : Fin k → J) :=
  ∑ f : V → S,if f v=l then X.siteTensor f b else 0

private theorem same_base (b : Fin k → J) :
    (∑ l,conj (X.baseTensor v l b)*X.baseTensor v l b)=
      ∑ f : V → S,∑ g : V → S,
        (if f v=g v then (1:ℂ) else 0)*(conj (X.siteTensor f b)*X.siteTensor g b) := by
  simp only [WickDiagram.baseTensor,map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [sum_eq_single (f v)]
  · by_cases h : f v=g v
    · simp [h]
    · simp [h,Ne.symm h]
  · intro l _ h
    simp [Ne.symm h]
  · simp

omit [DecidableEq V] in
private theorem same_order (f g : V → S) :
    (∑ b,conj (X.siteTensor f b)*X.siteTensor g b)=
      conj (X.siteWeight f)*X.siteWeight g*
      ∏ j,∑ i,conj (X.row j (f (X.r j)) i)*X.row j (g (X.r j)) i := by
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [WickDiagram.siteTensor,map_mul,map_prod,prod_mul_distrib]
  ring

theorem tail_graph_sum :
    ((∑ l,cMass (X.baseTensor v l):ℝ):ℂ)=
      graphSum (X.tailFrom v) (X.tailTo v) X.tailEdgeMatrix (X.paired X).weight := by
  classical
  have sq (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=conj z*z := by
    rw [Complex.ofReal_pow,Complex.conj_mul']
  simp only [cMass,Complex.ofReal_sum,sq]
  rw [sum_comm]
  simp_rw [same_base X v]
  rw [sum_comm,graphSum,←(Equiv.sumArrowEquivProdArrow V V S).symm.sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  have e : (Equiv.sumArrowEquivProdArrow V V S).symm (f,g)=Sum.elim f g := rfl
  rw [←mul_sum,same_order,e]
  simp only [WickDiagram.siteWeight,map_mul,map_prod,Fintype.prod_sum_type,Fintype.prod_option,
    edgeWeight,WickDiagram.tailFrom,WickDiagram.tailTo,WickDiagram.tailEdgeMatrix,
    WickDiagram.paired,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,Option.elim]
  ring

end
end SlabHeat3D.EulerSum
