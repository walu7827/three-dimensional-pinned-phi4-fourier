import SlabHeat3D.Band204Step
import SlabHeat3D.Band204Pack
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
open Matrix

private theorem wider204 {A : Mat} {r : ℕ} (q : range192 r A) (d : ℕ) :
    mask204 d*A*mask204 (d+r)=mask204 d*A := by
  ext i j
  rw [mask204,mask204,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases u : endDepth i.1≤d
  · by_cases v : endDepth j.1≤d+r
    · simp [v]
    have e : r<slabSteps i j := by
      unfold slabSteps
      unfold endDepth at u v
      omega
    simp [q i j e]
  · simp [u]

theorem approx_norm204 (d : ℕ) (A : Mat) {δ : ℝ} (q : ‖U⁻¹-A‖≤δ) :
    ‖up204 (mask204 d*A)‖≤1/ν+δ := by
  have v : ‖U⁻¹‖≤1/ν := by
    apply op192 (by positivity)
    intro x
    rw [div_pow,one_pow]
    exact physical_energy_inverse_root_bound p zero_le_one a s x
  have t := norm_sub_le U⁻¹ (U⁻¹-A)
  rw [sub_sub_cancel] at t
  exact (up_norm204 _).trans ((norm_mul_le (mask204 d) A).trans
    ((mul_le_mul (mask_norm204 d) (t.trans (add_le_add v q)) (norm_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))))

theorem local204 {A : Mat} {r : ℕ} (q : range192 r A) (d : ℕ) :
    band204 d =
      mom204 (mask204 d)+up204 (mask204 d*A)*low204 (mask204 (d+r)*U)+
        up204 (mask204 d*(U⁻¹-A))*low204 U := by
  have e : mask204 d*A*(mask204 (d+r)*U)+mask204 d*(U⁻¹-A)*U=mask204 d := by
    rw [←mul_assoc,wider204 q,mul_sub,sub_mul,mul_assoc (mask204 d) U⁻¹,
      (physical_energy_root_inverse p zero_le_one a s).1,mul_one]
    abel
  simp [band204,mom204,up204,low204,fromBlocks_multiply,fromBlocks_add,e]

theorem local_bound204 {A : Mat} {r : ℕ} (q : range192 r A) (d : ℕ)
    (h : Fin (k+1)) (x : X) {δ : ℝ} (z : ‖U⁻¹-A‖≤δ) :
    layerSize (leg194 (band204 d) h x) ≤
      layerSize (leg194 (mom204 (mask204 d)+up204 (mask204 d*A)*low204 (mask204 (d+r)*U)) h x)+
        δ*forwardCost ν 1*layerSize x := by
  rw [local204 p a s q d]
  change layerSize (mark204 h x (_+_))≤_
  rw [map_add]
  refine (add_size202 _ _).trans (add_le_add le_rfl ?_)
  refine (leg_size202 _ h x).trans (mul_le_mul_of_nonneg_right ?_ (layer_size_nonneg _))
  have v : ‖up204 (mask204 d*(U⁻¹-A))‖≤δ :=
    (up_norm204 _).trans ((norm_mul_le (mask204 d) (U⁻¹-A)).trans
      ((mul_le_mul (mask_norm204 d) z (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))))
  exact (norm_mul_le _ _).trans (mul_le_mul v ((low_norm204 U).trans (forward204 p a s))
    (norm_nonneg _) ((norm_nonneg _).trans z))

end
end SlabHeat3D.EulerSum
