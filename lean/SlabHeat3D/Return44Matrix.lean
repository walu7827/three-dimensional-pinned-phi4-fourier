import SlabHeat3D.Return44Stack
import SlabHeat3D.Return44Projection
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
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "R₀" => S → J → ℂ
local notation "Family" => Fin 4 → S → J → ℂ
local notation "Vol" => slabVolume n M
local notation "Tensor" => ComplexSlots J 4

def split44 (X : Type*) : (Fin 4 → X) ≃ (X × X) × (X × X) where
  toFun b := ((b 0,b 1),(b 2,b 3))
  invFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  left_inv b := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

def pos44 (l : S) (j : J) : ℂ := if Sum.inl l=j then 1 else 0

theorem pos44_frame : ReturnFrame (pos44 (n:=n) (M:=M)) 1 := by
  intro z
  simp only [pos44,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true,one_mul]
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- With rows indexed by the first two slots and columns by the
last two, this is (e⊗e)ᵀ Cᵀ (y⊗z), with coincident site indices. -/
def block44 (C : S → S → ℂ) (Y Z : R₀) :=
  rowJoin (fun p i => rowJoin C (fun p l => stack44 pos44 pos44 l p) i p)
    (fun p i => stack44 Y Z i p)

theorem block44_entry (C : S → S → ℂ) (Y Z : R₀) (b : Fin 4 → J) :
    block44 C Y Z (b 0,b 1) (b 2,b 3)=
      ∑ i,∑ l,C i l*(pos44 l (b 0)*pos44 l (b 1)*Y i (b 2)*Z i (b 3)) := by
  simp only [block44,rowJoin,stack44,sum_mul,mul_assoc]

theorem block44_gap {C D : S → S → ℂ} {Y Y' Z Z' : R₀} {K B e f : ℝ}
    (c : RowHSApprox Vol C D B f)
    (y : RowHSApprox Vol Y Y' K e) (z : RowHSApprox Vol Z Z' K e) :
    rowGap Vol (block44 C Y Z) (block44 D Y' Z')≤
      K*K*f+B*(K*e+K*e) := by
  have a := row_approx_same Vol zero_le_one (pos44_frame (n:=n) (M:=M))
  have d := row_approx_join c (row_approx_flip (stack44_approx a a))
  simpa only [one_mul,mul_one,mul_zero,add_zero] using
    (row_approx_join (row_approx_flip d) (row_approx_flip (stack44_approx y z))).gap

/-- The covariance is supplied as the transpose of Σ Pqᵀ, so the
same formula accepts its finite translation approximation. -/
def cov44 (W : Root) (l : S) : J → ℂ :=
  Sum.elim (fun j => (siteMoment (referenceGibbs W) false false j l:ℂ))
    (fun j => (siteMoment (referenceGibbs W) true false j l:ℂ))

def edge44 (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) (i l : S) :=
  returnMomentum (R v) i l*rowJoin (R (pairedTail v w)) Q i l

def term44 (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) : Tensor :=
  fun b => block44 (edge44 R Q v w) (R (pairedTail v (pairedTail w 0)))
    (R (pairedTail v (pairedTail w 1))) (b 0,b 1) (b 2,b 3)

def physical44 (R : Family) (Q : R₀) : Tensor :=
  (3:ℂ) • ∑ v,∑ w,term44 R Q v w

theorem physical44_exact (A : Quad) (t : ℝ) :
    slots44 U A t 1=physical44 (native44 U A t) (cov44 U) := by
  have e (r : R₀) (i l : S) : rowJoin r (cov44 U) i l=contraction44 U (r i) l := by
    rw [rowJoin,Fintype.sum_sum_type]
    rfl
  funext b
  simp only [physical44,slots44,Pi.smul_apply,sum_apply,term44,block44_entry,edge44,
    returnMomentum,e,pos44,graph44_tensor hν he hs,Matrix.one_apply,Matrix.vecMul_one]

theorem term44_gap {R R' : Family} {Q Q' : R₀} {K e : ℝ}
    (r : ∀ j,RowHSApprox Vol (R j) (R' j) K e) (c : RowHSApprox Vol Q Q' K e)
    (v : Fin 4) (w : Fin 3) :
    (Real.sqrt Vol)⁻¹*cLength (term44 R Q v w-term44 R' Q' v w)≤5*K^4*e := by
  have h := row_approx_product (row_momentum_gap (r v)) (row_approx_join (r (pairedTail v w)) c)
  have d := block44_gap h (r (pairedTail v (pairedTail w 0))) (r (pairedTail v (pairedTail w 1)))
  rw [rowGap,rowHS,cLength,cMass,←Equiv.sum_comp (split44 J)] at d
  exact d.trans_eq (by ring)

theorem physical44_gap {R R' : Family} {Q Q' : R₀} {K e : ℝ}
    (r : ∀ j,RowHSApprox Vol (R j) (R' j) K e) (c : RowHSApprox Vol Q Q' K e) :
    (Real.sqrt Vol)⁻¹*cLength (physical44 R Q-physical44 R' Q')≤180*K^4*e := by
  have vp := Real.sqrt_pos.mpr (slab_volume_pos (n:=n) (M:=M))
  let d := fun v w => term44 R Q v w-term44 R' Q' v w
  have h (v w) : cLength (d v w)≤Real.sqrt Vol*(5*K^4*e) :=
    (inv_mul_le_iff₀ vp).mp (term44_gap r c v w)
  have a (v) := coeff_sum univ (d v) _ (fun w _ => h v w)
  have b := coeff_sum univ (fun v b => ∑ w,d v w b) _ (fun v _ => a v)
  rw [physical44,physical44,←smul_sub,←sum_sub_distrib,coeff_smul]
  simp_rw [←sum_sub_distrib]
  rw [inv_mul_le_iff₀ vp]
  change ‖(3:ℂ)‖*cLength (∑ v,∑ w,d v w)≤_
  rw [show (∑ v,∑ w,d v w)=(fun b => ∑ v,∑ w,d v w b) by
    funext b; simp only [sum_apply] ]
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg (3:ℂ))).trans_eq ?_
  norm_num
  ring

end
end SlabHeat3D.EulerSum
