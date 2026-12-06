import SlabHeat3D.Period44Walk
import SlabHeat3D.Period44Coincidence
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
variable {ν : ℝ}

local notation "P₀" => barePeriodic ν n M
local notation "L₀" => (1+1/ν^2)

open Fin.CommRing

theorem walk44_add {A B : Root} {a b : ℝ}
    (p : ReturnFrame (complexStiffness A) a) (q : ReturnFrame (complexStiffness B) b) :
    ReturnFrame (complexStiffness (A+B)) (a+b) := by
  intro z
  have h := (coeff_add _ _).trans (add_le_add (p z) (q z))
  simpa only [complexStiffness,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    Matrix.add_apply,Complex.ofReal_add,mul_add,sum_add_distrib,add_mul,Pi.add_def] using h

theorem move44_frame (d : RelativeStep) {c : ℝ} (p : 0≤c) :
    ReturnFrame (complexStiffness (move44 d c:Root)) c := by
  intro z
  have e (i : S) : (∑ j,z j*complexStiffness (move44 d c) i j)=
      (c:ℂ)*z (i+wrapStep n M d) := by
    simp [complexStiffness,move44,apply_ite Complex.ofReal,mul_ite,mul_comm]
  simp_rw [e]
  rw [length_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  have t : cLength (fun i => z (i+wrapStep n M d))=cLength z :=
    congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight (wrapStep n M d)) (fun i => ‖z i‖^2))
  rw [t]

theorem walk44_frame (ν : ℝ) :
    ReturnFrame (complexStiffness (walk44 ν:Root)) (stepRatio44 ν) := by
  have a : 0≤stepWeight44 ν := by unfold stepWeight44; positivity
  have b : stepRatio44 ν=stepWeight44 ν+stepWeight44 ν+stepWeight44 ν+
      stepWeight44 ν+stepWeight44 ν+stepWeight44 ν := by unfold stepRatio44; ring
  rw [b]
  unfold walk44
  dsimp only
  exact walk44_add (walk44_add (walk44_add (walk44_add (walk44_add
    (move44_frame (1,0,0) a) (move44_frame (-1,0,0) a))
    (move44_frame (0,1,0) a)) (move44_frame (0,-1,0) a))
    (move44_frame (0,0,1) a)) (move44_frame (0,0,-1) a)

theorem walk44_green_frame (p : 0<ν) : ReturnFrame (complexStiffness P₀⁻¹) L₀ := by
  have a := period44_green (n:=n) (M:=M) p (le_refl (0:ℝ)) (by simpa using pow_pos p 4)
  exact a.second

/-- The remainder still contains the full inverse. Its frame bound
decays geometrically uniformly in both periods. -/
theorem walk44_tail (p : 0<ν) (k : ℕ) :
    ReturnFrame (complexStiffness (P₀⁻¹-paths44 ν k)) (stepRatio44 ν^k*L₀) := by
  induction k with
  | zero =>
    have e : (paths44 ν 0:Root)=0 := by ext; simp [paths44,move44]
    rw [e,sub_zero,pow_zero,one_mul]
    exact walk44_green_frame p
  | succ k ih =>
    have e : P₀⁻¹-paths44 ν (k+1)=walk44 ν*(P₀⁻¹-paths44 ν k) := by
      rw [paths44,mul_sub,←sub_sub,sub_left_inj,sub_eq_iff_eq_add]
      exact (walk44_inverse p).trans (add_comm _ _)
    have q := (step44_ratio p).1
    have r : 0≤stepRatio44 ν^k*L₀ := mul_nonneg (pow_nonneg q k) (by positivity)
    have h := return_frame_join q r (walk44_frame (n:=n) (M:=M) ν) (return_frame_flip r ih)
    rw [e,pow_succ',mul_assoc]
    intro z
    simpa only [complexStiffness,Matrix.map_apply,Complex.ofRealHom_eq_coe,
      Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul] using h z

end
end SlabHeat3D.EulerSum
