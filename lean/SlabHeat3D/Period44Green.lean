import SlabHeat3D.Static44Expansion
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
local notation "K" => physicalHartree n M hν zero_le_one he hs

local notation "P₀" => barePeriodic ν n M
local notation "Vol" => slabVolume n M
local notation "L₀" => (1+1/ν^2)

def greenError44 (ν ε : ℝ) (n : ℕ) :=
  (1+1/ν^2)*((1+1/ν^2)*(3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1))))

/-- The inverse identity in the open/periodic comparison, restricted to
positions. The two faces cost the square root of their volume fraction. -/
theorem period44_green :
    RowHSApprox Vol (complexStiffness K⁻¹) (complexStiffness P₀⁻¹) L₀
      (greenError44 ν ε n) := by
  have p : 0≤L₀ := by positivity
  have a := native_short_bounds (n:=n) (M:=M) hν he hs
  have b := periodic_short_bounds (n:=n) (M:=M) hν
  have w : RowHSApprox Vol (complexStiffness (shortChart K⁻¹))
      (complexStiffness (shortChart P₀⁻¹)) L₀ (greenError44 ν ε n) := by
    refine ⟨p,row_frame_of_pair p (short_initial_bound _ p a),
      row_frame_of_pair p (short_initial_bound _ p b),?_⟩
    rw [short_square_gap,short_distance_symm]
    exact (short_inverse_distance _ _ p a b).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (short_chart_distance hν he hs) p) p)
  let R := fun i : S => (Pi.single (.inl i) 1 : J → ℂ)
  have r : ReturnFrame R 1 := by
    intro z
    have eq (i : S) : (∑ j,z j*R i j)=z (.inl i) := by simp [R,Pi.single_apply,mul_ite]
    simp_rw [eq,one_mul]
    apply Real.sqrt_le_sqrt
    unfold cMass
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg ‖z (.inr i)‖)
  have d := row_approx_join (short_position_rows w) (row_approx_same Vol zero_le_one r)
  have e (A : Root) : rowJoin (fun i : S => complexStiffness (shortChart A) (.inl i)) R=
      (fun i j => complexStiffness A i j) := by
    funext i j
    simp [rowJoin,R,Pi.single_apply,mul_ite,complexStiffness,shortChart]
  rw [e,e,mul_one,one_mul,mul_zero,add_zero] at d
  exact d

theorem period44_mul {A B D E : Root} {a b d e : ℝ}
    (p : RowHSApprox Vol (complexStiffness A) (complexStiffness B) a d)
    (q : RowHSApprox Vol (complexStiffness D) (complexStiffness E) b e) :
    RowHSApprox Vol (complexStiffness (A*D)) (complexStiffness (B*E)) (a*b) (b*d+a*e) := by
  have h (X Y : Root) : complexStiffness (X*Y)=complexStiffness X*complexStiffness Y := by
    ext i j
    simp [complexStiffness,Matrix.mul_apply]
  rw [h,h]
  exact row_approx_join p (row_approx_flip q)

end
end SlabHeat3D.EulerSum
