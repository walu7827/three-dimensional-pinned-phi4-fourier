import SlabHeat3D.StoppedRead
import SlabHeat3D.ImpactPartition
import SlabHeat3D.PacketNormBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

/-- Partition the actual signed Hessian. Keep the entire stopped tail
and the difference between the partial scalar sum and the target. -/
theorem stopped_error_bound {d X T k ρ : ℝ} {s : Bool} {J : ℕ}
    (hw : ImpactWindows d X T s k J ρ) (hT : 0≤T) (hn : 0<n)
    (x : E → ℂ) (ξ : ℝ) (f : ℕ → ℂ) (z : ℂ) :
    cLength ((fun i => ∑ j,faceHessian A ξ i j*x j)-z • x)≤
      cLength (signedRead A x ξ (outsideImpacts n T ρ (impactTime d X s k) J))+
      (∑ i ∈ Finset.range J,cLength
        (signedRead A x ξ (impactInterval n (impactTime d X s k i) ρ)-f i • x))+
      (1/2)*cLength (slabEvolution A (T*n) x)+‖(∑ i ∈ Finset.range J,f i)-z‖*cLength x := by
  rw [←signed_read_full hν he hs x ξ,signed_read_partition hν he hs hw hT hn]
  let a := signedRead A x ξ (outsideImpacts n T ρ (impactTime d X s k) J)
  let b := fun i => signedRead A x ξ (impactInterval n (impactTime d X s k i) ρ)
  let c := signedRead A x ξ (Set.Ioi (T*n))
  let r := Finset.range J
  rw [show a+(∑ i ∈ r,b i)+c-z • x=
      a+(∑ i ∈ r,(b i-f i • x))+c+((∑ i ∈ r,f i)-z) • x by
        rw [sum_sub_distrib,sub_smul,Finset.sum_smul]; abel]
  refine (coeff_add _ _).trans (add_le_add ?_ (coeff_smul _ _).le)
  refine (coeff_add _ _).trans (add_le_add ?_
    (signed_read_tail hν he hs x ξ (mul_nonneg hT (Nat.cast_nonneg n))))
  refine (coeff_add _ _).trans (add_le_add le_rfl ?_)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

end
end SlabHeat3D
