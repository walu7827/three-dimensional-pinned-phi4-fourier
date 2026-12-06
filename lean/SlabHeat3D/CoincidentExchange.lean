import SlabHeat3D.CoincidentRead
import SlabHeat3D.CoincidentNorm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "B" => sym149 K Δ ε
local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ
local notation "P" => native44 U
local notation "castM" => (fun T : Root => fun i j => (T i j:ℂ))
local notation "hrow" => fun A t v => rowJoin (P A t v) (cov44 U)
local notation "mom" => fun A t v => returnMomentum (P A t v)

def primitive150 (W L X : Root) (e : ℝ) (A : Quad) (v w : Fin 4) (i : S) (t : ℝ) :=
  cPair (castM (sym149 L X e)) (rowJoin (native44 W A t v) (cov44 W) i)
    (rowJoin (native44 W A t w) (cov44 W) i)

def error150 (X : Root) (Y Z : Rows) (i : S) :=
  cPair (castM (rem149 X)) (returnMomentum Y i) (q149 Z i)

theorem r17_150 (A : Quad) (v w : Fin 4) (i : S) (t : ℝ) :
    HasDerivAt (primitive150 U K Δ ε A v w i)
      (-(cPair (castM B) ((mom) A t v i) ((hrow) A t w i)+
         cPair (castM B) ((hrow) A t v i) ((mom) A t w i))) t := by
  have d := HasDerivAt.fun_sum (u:=univ) (fun l _ =>
    HasDerivAt.fun_sum (u:=univ) (fun j _ =>
      ((link44_deriv p a s A v i l t).mul_const (B l j:ℂ)).fun_mul
        (link44_deriv p a s A w i j t)))
  apply d.congr_deriv
  simp only [cPair,neg_mul,mul_neg,sum_add_distrib,sum_neg_distrib,neg_add]

/-- The two choices of differentiated leg have the same remaining
quadratic tensor after symmetrization. Only J is transposed. -/
theorem exchange150 (A : Quad) (v w : Fin 4) (i : S) (t : ℝ) :
    read149 K Δ ε (P A t v) (P A t w) i+read149 K Δ ε (P A t w) (P A t v) i=
      -deriv (primitive150 U K Δ ε A v w i) t+
      (error150 Δ (P A t v) (P A t w) i+error150 Δ (P A t w) (P A t v) i) := by
  have e (x y : S → ℂ) : cPair (castM B) x y=cPair (castM B) y x := by
    unfold cPair
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    have h : B j l=B l j := congrArg (fun T : Root => T l j) (sym149_transpose p a s)
    simp only [h]
    ring
  rw [read149_split p a s,read149_split p a s,(r17_150 p a s A v w i t).deriv,
    e (returnMomentum (P A t w) i) (rowJoin (P A t v) (cov44 U) i)]
  unfold error150
  ring

/-- A common weight carries the two remaining labels. Group the twelve
ordered choices in (130) into the six strict pairs, including equal rows. -/
theorem labelled150 (A : Quad) (i : S) (t : ℝ)
    (f : Fin 4 → Fin 4 → ℂ) (hf : ∀ v w,f v w=f w v) :
    (∑ v,∑ w ∈ univ.erase v,f v w*read149 K Δ ε (P A t v) (P A t w) i)=
      ∑ v,∑ w ∈ univ.filter (v < ·),f v w*
        (-deriv (primitive150 U K Δ ε A v w i) t+
          (error150 Δ (P A t v) (P A t w) i+error150 Δ (P A t w) (P A t v) i)) := by
  let g := fun v w => f v w*read149 K Δ ε (P A t v) (P A t w) i
  have e (v) : (∑ w ∈ univ.erase v,g v w)=
      (∑ w ∈ univ.filter (v < ·),g v w)+∑ w ∈ univ.filter (· < v),g v w := by
    have dis : Disjoint (univ.filter (v < ·)) (univ.filter (· < v)) :=
      Finset.disjoint_left.mpr fun _ u z => lt_asymm (mem_filter.mp u).2 (mem_filter.mp z).2
    rw [←sum_union dis]
    congr 1
    ext w
    simp only [mem_erase,Finset.mem_univ,and_true,Finset.mem_union,mem_filter,true_and]
    omega
  change (∑ v,∑ w ∈ univ.erase v,g v w)=_
  simp_rw [e]
  have z : (∑ v,∑ w ∈ univ.filter (· < v),g v w)=
      ∑ v,∑ w ∈ univ.filter (v < ·),g w v := by
    simp only [sum_filter]
    rw [sum_comm]
  rw [sum_add_distrib,z,←sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold g
  rw [hf w v,←mul_add,exchange150 p a s]

end
end SlabHeat3D.EulerSum
