import SlabHeat3D.Avg196Window
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n) {R : ℝ} (ξ : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "S" => symmetricTensors J (k+1)
local notation "O" => physicalGrade p zero_le_one a U

/-- R22 (196), the three costs of one use of (178). The initial
endpoint vanishes by grade. The remaining terms are the final
endpoint, the raised grade and the generator remainder of (176). -/
def cost196 (ν B R : ℝ) (k : ℕ) (e h L : ℝ) :=
  h*(Real.sqrt (2*((k+1).factorial:ℝ))*(R*L))+
  e*(Real.sqrt B*(Real.sqrt (2*((k+3).factorial:ℝ))*
    (((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*(R*L))))+
  Real.sqrt B*(Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)*
    (e*(readingScale ν^2*(R*L))+e^2*(R*L)))

variable {B L : ℝ}
include hn in
theorem source196 (hB : 0≤B) (hr : 0<R) (hk : 2≤k)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)
    (x : S) (hx : layerSize x.val≤L) :
    ‖sourceRead ν 1 ε (B*n) ξ (O x.val)-
      sourceRead ν 1 ε (B*n) ξ (O (layerMean U R ξ x.val))‖≤
      cost196 ν B R k ε (Real.sqrt (1/((n:ℝ)+1))) L := by
  have ht : 0≤B*(n:ℝ) := by positivity
  have time : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  obtain ⟨w,z⟩ := window196 p a s ξ hr x
  let y : S := ⟨_,w⟩
  have hy : layerSize y.val≤R*L := z.trans (mul_le_mul_of_nonneg_left hx hr.le)
  have yl := layer_size_nonneg y.val
  have hl := (layer_size_nonneg x.val).trans hx
  obtain ⟨A,E,Q,d,h⟩ := full_grade_comparison (n:=n) (M:=M) (k:=k) p zero_le_one a s hn
    (show k+1≤k+3 by omega) le_rfl small
  obtain ⟨u,⟨hu,_,c⟩,_⟩ := h y
  obtain ⟨eq,err⟩ := signed_source_step p zero_le_one a hn ξ s ht hk hr x y rfl A d.grade
    (grade_growth hu) c
  have le : diagonalStarExponent ν 1≤fullGradeExponent ν 1 :=
    (component_exponent_le p 1).trans (le_add_of_nonneg_right zero_le_one)
  have ep := polar_endpoint_power p a hn (B*n)
    (temperate_complex_mem p zero_le_one a (grade_growth (d.grade y)))
  have power := (grade_star_transfer p zero_le_one a s d (diagonal_star_small le a small) y).2
  have up := physical_read_bound p zero_le_one a hn ξ s ht (k:=k+2)
    (show k+2+1≤k+3 from le_rfl) le_rfl small (raisedTensor U⁻¹ y).property
  rw [physical_grade_eq p zero_le_one a hu] at up
  have raise : layerSize (raisedTensor U⁻¹ y).val≤
      ((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*layerSize y.val :=
    direct_raise_size p zero_le_one a s y.val
  rw [eq,show ∀ b c d e : ℂ,b-c+d+e-b= -c+d+e by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_neg,mul_div_assoc,norm_mul,port_phase_unit,one_mul,physical_grade_eq p zero_le_one a (d.grade y)]
    exact ep.trans (mul_le_mul_of_nonneg_left
      (power.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    refine mul_le_mul_of_nonneg_left (up.trans ?_) a
    exact mul_le_mul time (mul_le_mul_of_nonneg_left
      (raise.trans (mul_le_mul_of_nonneg_left hy (by positivity))) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (layer_size_nonneg _)) (Real.sqrt_nonneg _)
  · refine err.trans (mul_le_mul time ?_ ?_ (Real.sqrt_nonneg _))
    · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact add_le_add (mul_le_mul_of_nonneg_left ((pair196 p a s y.val).trans
        (mul_le_mul_of_nonneg_left hy (sq_nonneg _))) a)
        (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
    · have q := (Real.sqrt_nonneg _).trans c
      exact q

end
end SlabHeat3D.EulerSum
