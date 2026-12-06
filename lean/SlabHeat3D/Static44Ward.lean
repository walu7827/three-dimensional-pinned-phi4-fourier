import SlabHeat3D.Static44Taylor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "V" => Phase n M

open Matrix

/-- Pull R10 (84) back to the physical coordinates of the two legs in (125). -/
theorem static44_ward (a b : J) :
    delta44 U ν ε a b=
      ((-ε*((U⁻¹ *ᵥ (fun i => chartEntry U⁻¹ a (.inl i))) ⬝ᵥ
        (Matrix.of (forceMoment44 C ν ε) *ᵥ
          (U *ᵥ (fun j => chartEntry U⁻¹ b (.inl j))))):ℝ):ℂ) := by
  have e (d : J) (x : V) : chartRead U (chartEntry U⁻¹ d) x=energyLeg 1 d x := by
    have r : energyTestRow U (Pi.single d 1)=chartEntry U⁻¹ d := by
      funext i
      simp [energyTestRow,Pi.single_apply]
    rw [chart_read_value,←r,energy_test_value hν he hs,single_dotProduct,one_mul]
    rfl
  have t : forceStaticDifference U C ν ε=forceMoment44 C ν ε := by
    funext i j
    rw [forceStaticDifference,force_harmonic_zero hν he hs,sub_zero]
    rfl
  have h := force_gap_ward hν he hs (chartEntry U⁻¹ a) (chartEntry U⁻¹ b)
  rw [forceGap,←chart_read_pair hν he hs,t] at h
  simp_rw [e] at h
  exact congrArg Complex.ofReal h

/-- Only the position block survives. This also removes the friction block
when the physical drift differentiates the same-site contraction in (126). -/
theorem static44_blocks (i j : S) :
    delta44 U ν ε (.inl i) (.inl j)=
      ((-ε*(K⁻¹*Matrix.of (forceMoment44 C ν ε)) i j:ℝ):ℂ) ∧
    delta44 U ν ε (.inl i) (.inr j)=0 ∧
    delta44 U ν ε (.inr i) (.inl j)=0 ∧
    delta44 U ν ε (.inr i) (.inr j)=0 := by
  have inv := physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one he hs
  have sq : U⁻¹*U⁻¹=K⁻¹ := by
    rw [←Matrix.mul_inv_rev,physical_energy_root_square]
  have r (k : S) : (fun l => chartEntry U⁻¹ (.inl k) (.inl l))=
      U⁻¹ *ᵥ Pi.single k 1 := by
    rw [mulVec_single_one]
    funext l
    exact congrArg (fun A : Root => A l k) inv.2.2
  have z (k : S) : (fun l => chartEntry U⁻¹ (.inr k) (.inl l))=0 := rfl
  simp only [static44_ward hν he hs,r,z,mulVec_zero,zero_dotProduct,dotProduct_zero,
    mul_zero,Complex.ofReal_zero,and_true]
  rw [mulVec_mulVec,sq,mulVec_mulVec _ U U⁻¹,inv.2.1,one_mulVec,mulVec_single_one,mulVec_single_one]
  have s (l : S) := real_green_symmetric (physical_Hartree_posDef hν zero_le_one he hs) i l
  simp only [dotProduct,Matrix.col,Matrix.transpose_apply,Matrix.mul_apply,s]

end
end SlabHeat3D.EulerSum
