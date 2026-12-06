import SlabHeat3D.ShortOutputRows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- R14 after (123). Keep the two columns separately and restrict
the row indices of the tensor product to the diagonal. -/
def stack44 (A B : X → Y → ℂ) (i : X) (p : Y × Y) := A i p.1*B i p.2

theorem stack44_frame {A B : X → Y → ℂ} {K L : ℝ} (p : 0≤K) (l : 0≤L)
    (a : ReturnFrame A K) (b : ReturnFrame B L) : ReturnFrame (stack44 A B) (K*L) := by
  intro z
  let u := fun i j => ∑ k,z (j,k)*B i k
  have e (i) : (∑ t,z t*stack44 A B i t)=∑ j,u i j*A i j := by
    rw [Fintype.sum_prod_type]
    simp only [u,stack44,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (mul_nonneg p l) (coeff_nonneg _))).mp
  have m (i) : ‖∑ j,u i j*A i j‖^2≤K^2*∑ j,‖u i j‖^2 := by
    have h := (return_dot_norm (u i) (A i)).trans
      (mul_le_mul_of_nonneg_left (return_frame_column (return_frame_flip p a) i) (coeff_nonneg _))
    rw [mul_comm] at h
    simpa only [mul_pow,c_length_sq,cMass] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have d (j) : (∑ i,‖u i j‖^2)≤L^2*∑ k,‖z (j,k)‖^2 := by
    simpa only [mul_pow,c_length_sq,cMass,u] using
      pow_le_pow_left₀ (coeff_nonneg _) (b (fun k => z (j,k))) 2
  simp only [mul_pow,c_length_sq,cMass]
  refine (sum_le_sum (fun i _ => m i)).trans ?_
  rw [←mul_sum,sum_comm,mul_assoc,Fintype.sum_prod_type,mul_sum _ _ (L^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => d j)) (sq_nonneg _)

theorem stack44_hs (A : X → Y → ℂ) {B : X → Y → ℂ} {L : ℝ}
    (l : 0≤L) (b : ReturnFrame B L) : rowHS (stack44 A B)≤L*rowHS A := by
  apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg l (row_hs_nonneg _))).mp
  rw [row_hs_sq,mul_pow,row_hs_sq,mul_sum]
  apply sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (coeff_nonneg _) (return_frame_column (return_frame_flip l b) i) 2
  rw [c_length_sq] at h
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [stack44,norm_mul,mul_pow,←mul_sum]
  rw [mul_comm (L^2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem stack44_approx {V K L e f : ℝ} {A B C D : X → Y → ℂ}
    (a : RowHSApprox V A B K e) (b : RowHSApprox V C D L f) :
    RowHSApprox V (stack44 A C) (stack44 B D) (K*L) (L*e+K*f) := by
  refine ⟨mul_nonneg a.pos b.pos,stack44_frame a.pos b.pos a.first b.first,
    stack44_frame a.pos b.pos a.second b.second,?_⟩
  apply row_gap_split (C:=stack44 (A-B) C) (D:=stack44 B (C-D))
  · funext i j
    simp only [Pi.sub_apply,Pi.add_apply,stack44]
    ring
  · exact row_gap_factor b.pos a.gap (stack44_hs _ b.pos b.first)
  · have h : rowHS (stack44 B (C-D))=rowHS (stack44 (C-D) B) := by
      apply (sq_eq_sq₀ (row_hs_nonneg _) (row_hs_nonneg _)).mp
      rw [row_hs_sq,row_hs_sq]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
      simp only [stack44,mul_comm]
    rw [h]
    exact row_gap_factor a.pos b.gap (stack44_hs _ a.pos a.second)

end
end SlabHeat3D.EulerSum
