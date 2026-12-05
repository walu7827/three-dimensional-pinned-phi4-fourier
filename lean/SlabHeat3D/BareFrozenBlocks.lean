import SlabHeat3D.BareShiftRows
import SlabHeat3D.BareWickRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem spatial_at (D : SpatialPolynomial) (X : ℝ) (z : PacketPoint) :
    spatialSymbol D (X,z.2)=spatialSymbol D z := by
  ext i j
  simp only [spatialSymbol,slabSymbol,modeSymbol,modeValue,D.fixed]

private theorem freeze_products (p r y : PacketPoint → Bool → ℂ) (X : ℝ) :
    (fun z : PacketPoint => shiftProducts p r y (X,z.2))=
      shiftProducts (fun z => p (X,z.2)) (fun z => r (X,z.2)) (fun z => y (X,z.2)) := by
  funext z i j
  simp only [shiftProducts,shiftSymmetric,shiftSandwich,shiftLink,matchedSymbol,reverseWave]

/-- The inner Haar convolutions use the same slow position on every
leg, including the reversed wave. Only the input depends on position. -/
theorem bare_freeze_output (D U Z : SpatialPolynomial) (f : Sym) (X : ℝ) :
    shiftOutputSymbol D U Z (fun z => f (X,z.2))=
      fun z => shiftOutputSymbol D U Z f (X,z.2) := by
  simp only [shiftOutputSymbol,freeze_products,spatial_at]

theorem bare_fixed_output_blocks (hm : Tendsto m atTop atTop)
    (D U Z : SpatialPolynomial) (P : κ → ScalarMode) (X : ℝ) :
    HasBlocks (m:=m) (fun _ => shiftOutput D U Z (fixedBoard (branchPolynomial P) X))
      (fun z => shiftOutputSymbol D U Z (branchMatrix (scalarPolynomial P)) (X,z.2)) := by
  have a := shift_output_blocks hm D U Z (fixed_blocks (branchPolynomial P) X)
  simp only [branch_polynomial_symbol,bare_freeze_output] at a
  exact a

/-- Parseval at zero displacement for the translation invariant
approximants. Transposing the second trace reverses all wave numbers. -/
theorem bare_fixed_wick (hm : Tendsto m atTop atTop) (T : ι → ScalarMode) (X : ℝ)
    {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym}
    (a : HasBlocks A (fun z => f (X,z.2))) (s : ∀ n,SameShift (A n))
    (c : ∀ i j,Continuous (fun z => f z i j))
    (sym : ∀ z i j,f (reverseWave z) j i=f z i j) :
    Tendsto (fun n => normalWickPair (fixedBoard (branchPolynomial T) X) (A n)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*barePolarRead f true (X,k) ∂waveLaw)) := by
  have b : HasBlocks (m:=m) (fun n => (A n)ᵀ) (fun z => f (X,z.2)) := by
    intro i j
    have e (z : PacketPoint) : f (X,(reverseWave z).2) j i=f (X,z.2) i j :=
      sym (X,z.2) i j
    simpa only [Matrix.transpose_apply,e] using blocks_transpose a i j
  have u := fixed_trace_pair hm T X a s c
  have v := fixed_trace_pair hm T X b (fun n => same_shift_transpose (s n)) c
  have g : Integrable (fun k => scalarPolynomial T (X,k)*barePolarRead f true (X,k)) waveLaw :=
    bare_wave_integrable (((scalar_polynomial_cont T).mul (bare_polar_cont c true)).comp
      (continuous_const.prodMk continuous_id))
  simp_rw [normal_wick_trace]
  rw [←bare_trace_read sym _ _ g]
  convert (u.add v).const_mul (1/4:ℂ) using 2
  ring

end
end SlabHeat3D
