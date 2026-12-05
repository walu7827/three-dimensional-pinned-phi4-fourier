import SlabHeat3D.BareIntegratedPair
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

variable {ν : ℝ}
local notation "U" => bareRoot ν n M

/-- Right multiplication by the bare square root on the second leg
of the inverse Fourier kernel leaves its wave number unchanged. -/
theorem bare_root_kernel (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ)
    (i j : Bool) (x y : I) :
    (∑ l : I,bareBranchBoard f X (energyIndex i x) (energyIndex j l)*(U l y:ℂ))=
      (∑ k : SlabGrid n M,slabChar k (-x+y)*
        (branchMatrix f (gridPoint X k) i j*(bareFrequency ν (gridPoint X k):ℂ)))/
          (slabVolume n M:ℂ) := by
  have s : Uᵀ=U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_root_positive hν).isHermitian.eq
  have u (l : I) : U l y=U y l := congrFun (congrFun s y) l
  simp only [bareBranchBoard,(energy_index_read _ _).1,(energy_index_read _ _).2,
    div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  have e := congrFun (bare_root_character hν k) y
  change (∑ l,(U y l:ℂ)*slabChar k l)=(bareFrequency ν (gridPoint X k):ℂ)*slabChar k y at e
  simp only [slab_char_add,u]
  conv_lhs =>
    arg 2
    ext l
    rw [show ∀ a b c d : ℂ,a*b*c*d=a*c*(d*b) by intros; ring]
  rw [←mul_sum,e]
  ring

def bareSpinSymbol (ν : ℝ) (f : PacketPoint → ℂ) (z : PacketPoint) (i j : Bool) :=
  (if j then branchMatrix f z i false else -branchMatrix f z i true)*(bareFrequency ν z:ℂ)

theorem bare_spin_reverse (ν : ℝ) (f : PacketPoint → ℂ) (z : PacketPoint) (i j : Bool) :
    bareSpinSymbol ν f (reverseWave z) j i= -bareSpinSymbol ν f z i j := by
  unfold bareSpinSymbol
  rw [reverse_frequency]
  cases i <;> cases j <;>
    simp [branchMatrix,polarSymbol,energyPolar,branchAmplitude,reverseWave] <;> ring_nf <;>
      rw [Complex.I_sq] <;> ring

theorem bare_spin_kernel (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ)
    (i j : Bool) (x y : I) :
    (∑ l : J,bareBranchBoard f X (energyIndex i x) l*
      (bareSpin ν l (energyIndex j y):ℂ))=
      (∑ k : SlabGrid n M,slabChar k (-x+y)*bareSpinSymbol ν f (gridPoint X k) i j)/
        (slabVolume n M:ℂ) := by
  rw [Fintype.sum_sum_type]
  cases j
  · simpa [bareSpin,energyIndex,bareSpinSymbol,←neg_div] using
      congrArg Neg.neg (bare_root_kernel hν f X i true x y)
  · simpa [bareSpin,energyIndex,bareSpinSymbol] using bare_root_kernel hν f X i false x y

/-- The Hessian of Q_h times the energy generator is skew for every
grid, including the self-inverse waves. -/
theorem bare_spin_pair_skew (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (a b : J) :
    (∑ l : J,bareBranchBoard f X a l*(bareSpin ν l b:ℂ))=
      -(∑ l : J,bareBranchBoard f X b l*(bareSpin ν l a:ℂ)) := by
  have e (i j : Bool) (x y : I) :
      (∑ l : J,bareBranchBoard f X (energyIndex i x) l*(bareSpin ν l (energyIndex j y):ℂ))=
        -(∑ l : J,bareBranchBoard f X (energyIndex j y) l*(bareSpin ν l (energyIndex i x):ℂ)) := by
    rw [bare_spin_kernel hν,bare_spin_kernel hν,←Equiv.sum_comp (Equiv.neg (SlabGrid n M))]
    simp only [Equiv.neg_apply,bare_char_reverse,bare_grid_reverse,bare_spin_reverse,
      show -(-x+y)= -y+x by abel,mul_neg,sum_neg_distrib,neg_div]
  cases a <;> cases b
  · exact e false false _ _
  · exact e false true _ _
  · exact e true false _ _
  · exact e true true _ _

end
end SlabHeat3D
