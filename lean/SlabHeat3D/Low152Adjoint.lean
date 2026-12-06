import SlabHeat3D.Force152Read
import SlabHeat3D.PositionDriftSign
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

/-- The harmonic adjoint on the centered position square. The two
transposed legs contribute equally. Momentum differentiation in
`force_diagonal_read` reads the harmonic position-momentum contraction. -/
theorem diagonal152_adjoint (X : Mat) (i : S) :
    (complexChart U⁻¹*hessian152 U (generator152 U X)*(complexChart U⁻¹)ᵀ)
      (.inl i) (.inl i)=(-2:ℂ)*forceDiagonal U (wick152 U X) i := by
  let R := complexChart U⁻¹
  let D := complexStiffness (energyDriftMatrix U)
  let H := hessian152 U X
  have sym : Hᵀ=H := Matrix.ext fun j k => symmetric152 p a s X k j
  have mom (b : J) : (R*(Dᵀ*H)) (.inl i) b= -H (.inr i) b := by
    change (∑ j,(siteReadingRow U⁻¹ false i j:ℂ)*
      (∑ r,(energyDriftMatrix U r j:ℂ)*H r b))=_
    rw [position_reads_transposed_leg p zero_le_one a s]
    simp [siteReadingRow,Fintype.sum_sum_type,chartEntry,apply_ite,ite_mul]
  have first : (R*(Dᵀ*H)*Rᵀ) (.inl i) (.inl i)= -forceDiagonal U (wick152 U X) i := by
    unfold wick152 fourthWick
    rw [force_diagonal_read p a s (symmetric152 p a s X)]
    rw [Matrix.mul_apply]
    simp only [mom,neg_mul,sum_neg_distrib,transpose_apply]
    congr 1
    unfold forcePair cPair
    simp [Pi.single_apply,apply_ite,ite_mul,energyTestRow,siteTestRow,R,complexChart,H]
  have flip : R*(H*D)*Rᵀ=(R*(Dᵀ*H)*Rᵀ)ᵀ := by
    simp only [transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  rw [hessian152_generator,polarDriftAction,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,
    flip,transpose_apply,first]
  ring

end
end SlabHeat3D.EulerSum
