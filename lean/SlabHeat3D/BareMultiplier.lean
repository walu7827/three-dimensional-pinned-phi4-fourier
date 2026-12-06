import SlabHeat3D.BareStencil
import SlabHeat3D.EnergyChartMatrix
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν : ℝ} (hν : 0<ν)
include hν

theorem bare_root_character (k : SlabGrid n M) :
    complexStiffness (bareRoot ν n M) *ᵥ slabChar k=
      (bareFrequency ν (gridPoint 0 k):ℂ) • slabChar k := by
  have p := bare_frequency_pos hν (gridPoint 0 k)
  have e : complexStiffness (barePeriodic ν n M) *ᵥ slabChar k=
      (bareFrequency ν (gridPoint 0 k):ℂ)^2 • slabChar k := by
    rw [←Complex.ofReal_pow,bare_frequency_square hν]
    funext x
    exact bare_character ν k x
  have b := packet_square_root_bound (bare_root_positive hν).posSemidef
    (bare_root_square hν) p (slabChar k)
  rw [e,sub_self,show cLength (0 : I → ℂ)=0 by simp [cLength,cMass]] at b
  exact sub_eq_zero.mp (coeff_zero (nonpos_of_mul_nonpos_right b p))

theorem bare_root_fourier (v : I → ℂ) (k : SlabGrid n M) :
    gridTransform (complexStiffness (bareRoot ν n M) *ᵥ v) k=
      (bareFrequency ν (gridPoint 0 k):ℂ)*gridTransform v k := by
  have t : (complexStiffness (bareRoot ν n M))ᵀ=complexStiffness (bareRoot ν n M) := by
    have e : (bareRoot ν n M)ᵀ=bareRoot ν n M := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (bare_root_positive (n:=n) (M:=M) hν).isHermitian.eq
    exact congrArg complexStiffness e
  change slabChar k ⬝ᵥ (complexStiffness (bareRoot ν n M) *ᵥ v)=_*(slabChar k ⬝ᵥ v)
  rw [dotProduct_mulVec,←mulVec_transpose,t,bare_root_character hν,smul_dotProduct,smul_eq_mul]

/-- Position followed by momentum, as in R6 (52). -/
def bareSymbol (ν : ℝ) (x : PacketPoint) (i j : Bool) : ℂ :=
  if i=j then (if i then 1 else (bareFrequency ν x:ℂ)) else 0

theorem bare_chart_multiplier (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (fun a => ∑ b,(chartEntry (bareRoot ν n M) a b:ℂ)*v b) k i=
      ∑ j,bareSymbol ν (gridPoint 0 k) i j*gridPair v k j := by
  cases i
  · simp only [gridPair,energyIndex,Bool.false_eq_true,if_false,Fintype.sum_sum_type,chartEntry,
      Complex.ofReal_zero,zero_mul,sum_const_zero,add_zero,bareSymbol,Fintype.sum_bool,
      if_true,zero_add]
    exact bare_root_fourier hν (fun a => v (.inl a)) k
  · simp [gridPair,energyIndex,Fintype.sum_sum_type,chartEntry,bareSymbol,apply_ite Complex.ofReal,ite_mul]

end
end SlabHeat3D
