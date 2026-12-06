import SlabHeat3D.ShiftMatchedRows
import SlabHeat3D.ShiftShortIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))

local notation "Line" => PacketPoint → Bool → ℂ

theorem shift_rows_add {A B : ∀ n,S n → S n → ℂ} {f g : PacketPoint → ℂ} (a : HasRows A f) (b : HasRows B g) :
    HasRows (fun n x y => A n x y+B n x y) (fun x => f x+g x) := by
  have h (i : Bool) : HasRows (if i then A else B) (if i then f else g) := by
    cases i
    · exact b
    · exact a
  simpa only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] using rows_sum h

theorem shift_rows_scale {A : ∀ n,S n → S n → ℂ} {f : PacketPoint → ℂ} (a : HasRows A f) (z : ℂ) :
    HasRows (fun n x y => z*A n x y) (fun x => z*f x) := by
  simpa only [mul_comm _ z] using rows_scale a z

def HasShortRows (P : ∀ n,S n → E n → ℂ) (p : Line) :=
  ∀ j,HasRows (m:=m) (fun n a b => P n a (energyIndex j b)) (fun x => p x j)

def shiftLink (p r : Line) (x : PacketPoint) :=
  ∑ j,p x j*r (reverseWave x) j

theorem shift_link_rows {P R : ∀ n,S n → E n → ℂ} {p r : Line} (a : HasShortRows P p) (b : HasShortRows R r) :
    HasRows (m:=m) (fun n => returnLink (P n) (R n)) (shiftLink p r) := by
  have e (n) (v : E n → ℂ) : (∑ z,v z)=∑ j,∑ x,v (energyIndex j x) := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm]
    rfl
  unfold returnLink
  simp_rw [e]
  exact rows_sum (fun j => rows_compose (a j) (rows_transpose (b j)))

def shiftSandwich (h : PacketPoint → ℂ) (p r : Line) (x : PacketPoint) (i j : Bool) :=
  p (reverseWave x) i*(h x*r x j)

def shiftSymmetric (h : PacketPoint → ℂ) (p r : Line) (x : PacketPoint) (i j : Bool) :=
  shiftSandwich h p r x i j+shiftSandwich h p r (reverseWave x) j i

theorem shift_symmetric_rows {H : ∀ n,S n → S n → ℂ} {P R : ∀ n,S n → E n → ℂ} {h : PacketPoint → ℂ} {p r : Line}
    (d : HasRows H h) (a : HasShortRows P p) (b : HasShortRows R r) (i j : Bool) :
    HasRows (m:=m) (fun n x y => returnSymmetric (H n) (P n) (R n)
      (energyIndex i x) (energyIndex j y)) (fun x => shiftSymmetric h p r x i j) := by
  have q (v w : Bool) : HasRows (m:=m) (fun n x y => returnSandwich (H n) (P n) (R n)
      (energyIndex v x) (energyIndex w y)) (fun x => shiftSandwich h p r x v w) := by
    simp only [returnSandwich,cPair,mul_assoc,←mul_sum]
    exact rows_compose (rows_transpose (a v)) (rows_compose d (b w))
  exact shift_rows_add (q i j) (rows_transpose (q j i))

/-- The three R12 contractions in the frozen energy Hessian. Transpose
reverses all wave numbers. Entrywise products become Haar convolutions. -/
def shiftProducts (p r y : Line) (x : PacketPoint) : Matrix Bool Bool ℂ :=
  let h := shiftLink p r
  let a := matchedSymbol h (fun z => p z true)
  fun i j =>
    18*shiftSymmetric (matchedSymbol a h) y r x i j+
    36*shiftSymmetric (matchedSymbol a (shiftLink y r)) p r x i j+
    18*shiftSymmetric (matchedSymbol (matchedSymbol h (fun z => y z true)) h) p r x i j

theorem shift_product_blocks (hm : Tendsto m atTop atTop)
    {P R Y : ∀ n,S n → E n → ℂ} {p r y : Line}
    (a : HasShortRows P p) (b : HasShortRows R r) (c : HasShortRows Y y) :
    HasBlocks (m:=m) (fun n => returnProducts (P n) (R n) (Y n)) (shiftProducts p r y) := by
  intro i j
  have h := shift_link_rows a b
  have v := rows_matched hm h (a true)
  exact shift_rows_add (shift_rows_add
    (shift_rows_scale (shift_symmetric_rows (rows_matched hm v h) c b i j) 18)
    (shift_rows_scale (shift_symmetric_rows (rows_matched hm v (shift_link_rows c b)) a b i j) 36))
    (shift_rows_scale (shift_symmetric_rows (rows_matched hm (rows_matched hm h (c true)) h) a b i j) 18)

end
end SlabHeat3D
