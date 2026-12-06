import SlabHeat3D.BareNormalTensor
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))

variable {d : ℕ}

theorem normal_tensor_permute (z : J → ℝ) (K : ComplexSlots J d) (p : Equiv.Perm (Fin d)) :
    normalTensorRead z (K ∘ slotPerm p)=normalTensorRead z K := by
  let c := fun a : Fin d → J => appellCoefficient (energyNormal J)
    (fun i (y : EuclideanSpace ℝ J) => y (a i)) univ (WithLp.toLp 2 z)
  have h (a) : c (slotPerm p a)=c a := by
    have e := appell_map (energyNormal J) (fun i (y : EuclideanSpace ℝ J) => y (a i))
      p.toEmbedding univ (WithLp.toLp 2 z)
    rw [map_univ_equiv] at e
    exact e.symm
  change (∑ a,(c a:ℂ)*K (slotPerm p a))=∑ a,(c a:ℂ)*K a
  conv_rhs => rw [←Equiv.sum_comp (slotPerm p)]
  simp_rw [h]

theorem normal_tensor_sym (z : J → ℝ) (K : ComplexSlots J d) :
    normalTensorRead z (symSlots K)=normalTensorRead z K := by
  rw [symSlots,map_smul,map_sum]
  simp_rw [normal_tensor_permute,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,Fintype.card_perm,Fintype.card_fin,
    Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero d),
    one_smul]

/-- Three position legs and one momentum row, all at the same site.
The derivative of Q cancels the half, leaving only the minus sign. -/
def bareForceTensor (A : Sq) (p : I → J → ℝ) (q : J → J → ℝ) : ComplexSlots J 4 :=
  -symSlots (∑ i,attachThree (p i) (∑ b,A (.inr i) b • fourthSingle (q b)))

theorem bare_force_tensor_read (A : Sq) (p : I → J → ℝ) (q : J → J → ℝ)
    (V : Matrix I I ℝ) (x : Ph) :
    normalTensorRead (energyChart V x) (bareForceTensor A p q)=
      ∑ i,∑ b,(-A (.inr i) b)*(returnFourth V (p i) (q b) x:ℂ) := by
  rw [bareForceTensor,map_neg,normal_tensor_sym]
  simp_rw [attach_sum,attach_smul,map_sum,map_smul,normal_fourth_read,smul_eq_mul,
    neg_mul,sum_neg_distrib]

theorem bare_force_pure_fourth (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (x : Ph) :
    bareForce ν f X x=normalTensorRead (energyChart U x)
      (bareForceTensor (bareBranchBoard f X) aRow unitRow) := by
  rw [bare_fourth_force hν,bare_force_tensor_read]
  simp only [fourthInput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end
end SlabHeat3D
