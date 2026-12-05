import SlabHeat3D.ReturnWindow
import SlabHeat3D.ReturnReadDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Rectangular Hilbert–Schmidt norm. The same physical volume is used
for site rows, energy rows and both square matrices in R9 §3. -/
def rowHS (A : X → Y → ℂ) := cLength (fun p : X × Y => A p.1 p.2)

def rowGap (V : ℝ) (A B : X → Y → ℂ) := (Real.sqrt V)⁻¹*rowHS (A-B)

theorem row_hs_sq (A : X → Y → ℂ) : rowHS A^2=∑ i,∑ j,‖A i j‖^2 := by
  rw [rowHS,c_length_sq,cMass,Fintype.sum_prod_type]

theorem row_hs_nonneg (A : X → Y → ℂ) : 0≤rowHS A := coeff_nonneg _

theorem row_hs_flip (A : X → Y → ℂ) : rowHS (fun j i => A i j)=rowHS A := by
  apply (sq_eq_sq₀ (row_hs_nonneg _) (row_hs_nonneg _)).mp
  rw [row_hs_sq,row_hs_sq,sum_comm]

theorem row_hs_add (A B : X → Y → ℂ) : rowHS (A+B)≤rowHS A+rowHS B :=
  coeff_add (fun p : X × Y => A p.1 p.2) (fun p => B p.1 p.2)

theorem row_hs_frame (A : X → Y → ℂ) : ReturnFrame A (rowHS A) := by
  intro z
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (row_hs_nonneg _) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,row_hs_sq,sum_mul]
  apply sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (norm_nonneg _) (return_dot_norm z (A i)) 2
  rw [mul_pow,c_length_sq (A i),mul_comm] at h
  exact h

/-- Both unchanged factors stay bounded as operators. Only the
difference is charged in normalized HS. -/
structure RowHSApprox (V : ℝ) (A B : X → Y → ℂ) (K e : ℝ) : Prop where
  pos : 0≤K
  first : ReturnFrame A K
  second : ReturnFrame B K
  gap : rowGap V A B≤e

theorem row_approx_same (V : ℝ) {A : X → Y → ℂ} {K : ℝ} (p : 0≤K) (a : ReturnFrame A K) :
    RowHSApprox V A A K 0 :=
  ⟨p,a,a,by simp [rowGap,rowHS,cLength,cMass]⟩

theorem row_approx_flip {V K e : ℝ} {A B : X → Y → ℂ} (a : RowHSApprox V A B K e) :
    RowHSApprox V (fun j i => A i j) (fun j i => B i j) K e := by
  refine ⟨a.pos,return_frame_flip a.pos a.first,return_frame_flip a.pos a.second,?_⟩
  exact (congrArg ((Real.sqrt V)⁻¹*·) (row_hs_flip (A-B))).le.trans a.gap

end
end SlabHeat3D
