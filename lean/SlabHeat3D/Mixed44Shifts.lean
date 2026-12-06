import SlabHeat3D.Parts44Diagonal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

local notation "Square" => Matrix S S ℂ

/-- Fixed scalar translations in (51). Wrapping is done only when
evaluating them on a particular slab. -/
structure Shifts44 where
  Index : Type
  finite : Fintype Index
  step : Index → RelativeStep
  weight : Index → ℂ

attribute [instance] Shifts44.finite

def shiftEntry44 (d : RelativeStep) (c : ℂ) : Square :=
  Matrix.of fun i j => if j=i+wrapStep n M d then c else 0

def Shifts44.board (P : Shifts44) : Square :=
  ∑ i,shiftEntry44 (P.step i) (P.weight i)

def Shifts44.product (P Q : Shifts44) : Shifts44 :=
  ⟨P.Index × Q.Index,inferInstance,fun z => P.step z.1+Q.step z.2,
    fun z => P.weight z.1*Q.weight z.2⟩

def Shifts44.neg (P : Shifts44) : Shifts44 :=
  ⟨P.Index,P.finite,P.step,fun i => -P.weight i⟩

theorem shiftEntry44_mul (d e : RelativeStep) (c f : ℂ) :
    (shiftEntry44 d c:Square)*shiftEntry44 e f=shiftEntry44 (d+e) (c*f) := by
  have w : wrapStep n M (d+e)=wrapStep n M d+wrapStep n M e := by
    simp [wrapStep,Prod.mk_add_mk]
  ext i j
  rw [Matrix.mul_apply,sum_eq_single (i+wrapStep n M d)]
  · simp [shiftEntry44,w,add_assoc,mul_ite]
  · intro l _ ne
    simp [shiftEntry44,ne]
  · simp

theorem Shifts44.board_product (P Q : Shifts44) :
    ((P.product Q).board:Square)=P.board*Q.board := by
  unfold board product
  rw [Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum,shiftEntry44_mul]

theorem Shifts44.board_comm (P Q : Shifts44) :
    (P.board:Square)*Q.board=Q.board*P.board := by
  unfold board
  simp only [sum_mul]
  simp only [mul_sum,shiftEntry44_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm,mul_comm]

theorem Shifts44.board_neg (P : Shifts44) : (P.neg.board:Square)= -P.board := by
  ext i j : 1
  simp [board,neg,Matrix.sum_apply,shiftEntry44,←sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

def Shifts44.mode (P : Shifts44) (i : P.Index) : SlabMode :=
  ⟨false,false,(P.step i).1,(P.step i).2.1,(P.step i).2.2,fun _ => P.weight i,continuous_const⟩

theorem Shifts44.exchange (P : Shifts44) :
    (board44 (switchTerms44 P.mode):Mat)=Matrix.fromBlocks 0 P.board P.board 0 := by
  rw [switch44_board]
  ext i j : 1
  cases i <;> cases j <;> simp [switch44,board44,slabQuantize,mode,modeMatrix,modeStep,
    energyIndex,packetSite,packetMomentum,board,Matrix.sum_apply,shiftEntry44,wrapStep]

end
end SlabHeat3D.EulerSum
