import SlabHeat3D.ClosingMass
import SlabHeat3D.BarePeriodicRoot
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs

private theorem root_mass_sub (B D : Matrix I I ℝ) :
    Real.sqrt (rootMass (B-D))≤Real.sqrt (rootMass B)+Real.sqrt (rootMass D) := by
  have a := coeff_sub (fun x : I × I => (B x.1 x.2:ℂ)) (fun x => (D x.1 x.2:ℂ))
  simpa only [rootMass,cLength,cMass,Fintype.sum_prod_type,Pi.sub_apply,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,Matrix.sub_apply] using a

theorem stiffness_split :
    K-barePeriodic ν n M=
      Matrix.diagonal (fun i => 3*ε*vH i)-closingIncidenceᵀ*closingIncidence := by
  unfold physicalHartree barePeriodic torusHartree hartreeMatrix
  simp only [one_smul,mul_zero,zero_mul,add_zero]
  rw [←sub_sub,add_sub_add_right_eq_sub,diagonal_sub]
  simp only [add_sub_cancel_left]

private theorem mass_diagonal :
    rootMass (Matrix.diagonal (fun i => 3*ε*vH i))≤slabVolume n M*(3*ε*(1/ν^2))^2 := by
  rw [root_mass_trace,diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
  have card : (Fintype.card I:ℝ)=slabVolume n M := by
    rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    rfl
  rw [←card,←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_le_sum
  intro i _
  have e := (physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).1 i
  rw [←sq]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) e.1.le)
    (mul_le_mul_of_nonneg_left e.2 (by positivity)) 2

/-- R6 after (51). Both area and volume remain visible before normalization. -/
theorem stiffness_mass_bound :
    Real.sqrt (rootMass (K-barePeriodic ν n M))≤
      Real.sqrt (slabVolume n M)*(3*ε*(1/ν^2))+2*Real.sqrt (area M) := by
  rw [stiffness_split]
  refine (root_mass_sub _ _).trans (add_le_add ?_ ?_)
  · apply (Real.sqrt_le_sqrt (mass_diagonal (n:=n) (M:=M) hν he hs)).trans_eq
    rw [Real.sqrt_mul slab_volume_pos.le,Real.sqrt_sq (by positivity)]
  · apply (Real.sqrt_le_sqrt closing_mass_bound).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]

end
end SlabHeat3D
