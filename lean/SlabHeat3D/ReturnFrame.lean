import SlabHeat3D.FourthBlock
import SlabHeat3D.PairMatrixBounds
import SlabHeat3D.AbsoluteRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Rectangular row operators in R12 §3, in the bilinear convention of cPair. -/
def ReturnFrame (A : X → Y → ℂ) (K : ℝ) : Prop :=
  ∀ z,cLength (fun i => ∑ j,z j*A i j)≤K*cLength z

theorem return_dot_norm (v w : X → ℂ) :
    ‖∑ i,v i*w i‖≤cLength v*cLength w := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem return_dual_length {v : X → ℂ} {L : ℝ} (p : 0≤L)
    (h : ∀ z,‖∑ i,z i*v i‖≤L*cLength z) : cLength v≤L := by
  have k := h (fun i => conj (v i))
  have e : (∑ i,conj (v i)*v i)=(cMass v:ℂ) := by
    simp only [cMass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg _),
    show cLength (fun i => conj (v i))=cLength v by simp [cLength,cMass],←c_length_sq,sq] at k
  rcases (coeff_nonneg v).eq_or_lt with a|a
  · exact a.ge.trans p
  exact le_of_mul_le_mul_right k a

theorem return_frame_flip {A : X → Y → ℂ} {K : ℝ} (p : 0≤K) (h : ReturnFrame A K) :
    ReturnFrame (fun j i => A i j) K := by
  intro z
  apply return_dual_length (mul_nonneg p (coeff_nonneg z))
  intro w
  have e : (∑ j,w j*(∑ i,z i*A i j))=∑ i,z i*(∑ j,w j*A i j) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  exact ((return_dot_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h w) (coeff_nonneg _))).trans_eq (by ring)

theorem return_frame_column {A : X → Y → ℂ} {K : ℝ} (h : ReturnFrame A K) (j : Y) :
    cLength (fun i => A i j)≤K := by
  classical
  have a := h (Pi.single j 1)
  rw [single_length] at a
  simpa [Pi.single_apply,ite_mul] using a

theorem return_frame_join {A : X → Y → ℂ} {B : Z → Y → ℂ} {K L : ℝ}
    (p : 0≤K) (q : 0≤L) (a : ReturnFrame A K) (b : ReturnFrame B L) :
    ReturnFrame (fun i l => ∑ j,A i j*B l j) (K*L) := by
  intro z
  have e (i : X) : (∑ l,z l*∑ j,A i j*B l j)=∑ j,(∑ l,z l*B l j)*A i j := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [mul_assoc]
  exact (a _).trans (mul_le_mul_of_nonneg_left (return_frame_flip q b z) p)

end
end SlabHeat3D
