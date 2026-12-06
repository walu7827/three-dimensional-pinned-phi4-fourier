import SlabHeat3D.FixedShiftLimit
import SlabHeat3D.ShiftProductSymbol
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
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

theorem shift_selected_blocks (hm : Tendsto m atTop atTop)
    {P R Y : ∀ n,Matrix (E n) (E n) ℂ} {p r y : Sym}
    (a : HasBlocks P p) (b : HasBlocks R r) (c : HasBlocks Y y) :
    HasBlocks (m:=m) (fun n => returnProducts (fun i => P n (.inl i))
      (fun i => R n (.inl i)) (fun i => Y n (.inr i)))
      (shiftProducts (fun x => p x false) (fun x => r x false) (fun x => y x true)) :=
  shift_product_blocks hm
    (P:=fun n i => P n (.inl i)) (R:=fun n i => R n (.inl i)) (Y:=fun n i => Y n (.inr i))
    (p:=fun x => p x false) (r:=fun x => r x false) (y:=fun x => y x true)
    (fun j => a false j) (fun j => b false j) (fun j => c true j)

/-- Evaluate all factors at the same slow position. Only the wave
variables inside matchedSymbol are integrated. -/
def shiftOutputSymbol (D X Z : SpatialPolynomial) (f : Sym) :=
  let d := fun x => spatialSymbol D x
  let p := fun x => spatialSymbol X x*d x
  let r := fun x => spatialSymbol Z x*d x
  let y := fun x => f x*(d x*p x)
  shiftProducts (fun x => p x false) (fun x => r x false) (fun x => y x true)

theorem shift_output_blocks (hm : Tendsto m atTop atTop) (D X Z : SpatialPolynomial)
    {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym} (a : HasBlocks A f) :
    HasBlocks (m:=m) (fun n => shiftOutput D X Z (A n)) (shiftOutputSymbol D X Z f) := by
  have d := spatial_blocks (m:=m) D
  have p := blocks_mul (spatial_blocks X) d
  have r := blocks_mul (spatial_blocks Z) d
  have y := blocks_mul a (blocks_mul d p)
  exact shift_selected_blocks hm p r y

def shiftIntegralSymbol {ι : Type} [Fintype ι] (L : ℝ) (D Z : SpatialPolynomial)
    (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ) (f : Sym) (x : PacketPoint) :
    Matrix Bool Bool ℂ :=
  fun a b => ∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*shiftOutputSymbol D (X i) Z f x a b

theorem shift_integral_blocks (hm : Tendsto m atTop atTop)
    {ι : Type} [Fintype ι] (L : ℝ) (D Z : SpatialPolynomial)
    (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ)
    {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym} (a : HasBlocks A f) :
    HasBlocks (m:=m) (fun n => shiftIntegral L D Z X w (A n))
      (shiftIntegralSymbol L D Z X w f) := by
  intro i j
  exact rows_sum fun k => shift_rows_scale (shift_output_blocks hm D (X k) Z a i j)
    (∫ t in Ioc 0 L,(w k t:ℂ))

end
end SlabHeat3D
