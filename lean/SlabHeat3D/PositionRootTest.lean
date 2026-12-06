import SlabHeat3D.ScoreCancellation
import SlabHeat3D.HartreeEnergyRoot
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "C" => fun i : Site n M => ∫ x : Phase n M,(Prod.fst x i)^2 ∂gibbs n M ν g ε
variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A₀" => physicalHartree n M hν hg he hs
local notation "c₀" => hartreeProfile n M hν hg he hs

theorem energy_root_site_norm (i : I) :
    (∑ j,((U⁻¹ *ᵥ (Pi.single i 1)) j)^2)=c₀ i := by
  obtain ⟨_,hu,ht⟩ := physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs
  have e : (A₀)⁻¹=U⁻¹*U⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [←physical_energy_root_square,mul_assoc,←mul_assoc U U⁻¹,hu,one_mul,hu]
  have d : c₀ i=(A₀)⁻¹ i i := (physical_hartree_self_consistent hν hg he hs).2.1 i
  rw [d,e,Matrix.mul_apply,mulVec_single_one]
  apply Finset.sum_congr rfl
  intro j _
  have t : U⁻¹ j i=U⁻¹ i j := congrArg (fun X : Matrix I I ℝ => X i j) ht
  change (U⁻¹ j i)^2=_
  rw [t,sq]

theorem energy_root_pair (y q : Conf) : (U *ᵥ y) ⬝ᵥ q=y ⬝ᵥ (U *ᵥ q) := by
  have t : (U)ᵀ=U := by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef (n:=n) (M:=M) hν hg he hs).isHermitian.eq
  rw [dotProduct_mulVec,←mulVec_transpose,t]

theorem position_root_test (b : ℝ) (hb : 0≤b) (hd : ∀ i,|(C) i-c₀ i|≤b) (y : Conf) :
    |(∫ x : Ph,(y ⬝ᵥ (U *ᵥ x.1))^2 ∂G)-(∑ i,y i^2)|≤
      ((24*ε^2/ν^6+3*ε*b)/ν^2)*(∑ i,y i^2) := by
  have hc := (physical_hartree_self_consistent (n:=n) (M:=M) hν hg he hs).1
  have u := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.1
  have h := position_score_bound hν hg he c₀ (U⁻¹ *ᵥ y)
    (fun i => ⟨(hc i).1.le,(hc i).2⟩) b hd
  have e : hartreeMatrix ν g ε c₀ *ᵥ (U⁻¹ *ᵥ y)=U *ᵥ y := by
    change A₀ *ᵥ _=_
    rw [←physical_energy_root_square,mulVec_mulVec,mul_assoc,u,mul_one]
  have d : (U *ᵥ y) ⬝ᵥ (U⁻¹ *ᵥ y)=∑ i,y i^2 := by
    rw [energy_root_pair,mulVec_mulVec,u,one_mulVec]
    simp only [dotProduct,sq]
  rw [e,d] at h
  simp only [linearPosition,energy_root_pair] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (physical_energy_inverse_root_bound hν hg he hs y)
    (by positivity : 0≤24*ε^2/ν^6+3*ε*b)).trans
  exact le_of_eq (by ring)

theorem position_diagonal_feedback (b : ℝ) (hb : 0≤b)
    (hd : ∀ i,|(C) i-c₀ i|≤b) (i : I) :
    |(C) i-c₀ i|≤(24*ε^2/ν^6+3*ε*b)/ν^4 := by
  have h := position_root_test hν hg he hs b hb hd (U⁻¹ *ᵥ Pi.single i 1)
  have e (q : Conf) : (U⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ q)=q i := by
    rw [←energy_root_pair,mulVec_mulVec,(physical_energy_root_inverse hν hg he hs).2.1,
      one_mulVec,single_dotProduct,one_mul]
  simp_rw [e,energy_root_site_norm] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left
    (((physical_hartree_self_consistent hν hg he hs).1 i).2) (by positivity)).trans
  exact le_of_eq (by ring)


end
end SlabHeat3D
