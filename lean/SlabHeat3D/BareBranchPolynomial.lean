import SlabHeat3D.BareBranchGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

variable {ι : Type} [Fintype ι]

theorem bare_fixed_grid (T : ι → SlabMode) (X : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (fixedBoard T X *ᵥ v) k i=
      ∑ j,slabSymbol T (gridPoint X k) i j*gridPair v k j := by
  have e : fixedBoard T X *ᵥ v=frozenSlab T X v := by
    funext a
    rw [fixedBoard,mulVec,dotProduct,slab_quantize_action,frozenSlab]
    refine sum_congr rfl fun l _ => ?_
    rw [mode_matrix_action]
    simp only [Function.comp_apply,atPosition,readMode,modeStep]
    split <;> simp
  rw [e,grid_frozen_slab]

theorem bare_grid_single (b : J) (k : SlabGrid n M) (j : Bool) :
    gridPair (Pi.single b 1) k j=
      if j=packetMomentum b then slabChar k (packetSite b) else 0 := by
  cases b <;> cases j <;>
    simp [gridPair,gridTransform,energyIndex,packetSite,packetMomentum,Pi.single_apply,mul_ite]

/-- The spectral matrix agrees at each size with the polynomial
quantization already used in the periodic Wick test. -/
theorem bare_branch_polynomial (T : ι → ScalarMode) (X : ℝ) :
    (bareBranchBoard (scalarPolynomial T) X : Sq)=fixedBoard (branchPolynomial T) X := by
  let A : Sq := fixedBoard (branchPolynomial T) X
  have v : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  ext a b
  have u (k : SlabGrid n M) (i : Bool) :
      gridPair (A.col b) k i=branchMatrix (scalarPolynomial T) (gridPoint X k) i (packetMomentum b)*
        slabChar k (packetSite b) := by
    unfold A
    rw [←mulVec_single_one,bare_fixed_grid,branch_polynomial_symbol]
    simp [bare_grid_single,mul_ite]
  have r : energyIndex (packetMomentum a) (packetSite a)=a := by
    cases a <;> rfl
  have e := bare_grid_inversion (fun y => A.col b (energyIndex (packetMomentum a) y)) (packetSite a)
  rw [r] at e
  rw [bareBranchBoard,div_eq_iff v,mul_comm]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) e
  change _=slabChar k (-packetSite a)*gridPair (A.col b) k (packetMomentum a)
  rw [u,slab_char_add]
  ring

end
end SlabHeat3D
