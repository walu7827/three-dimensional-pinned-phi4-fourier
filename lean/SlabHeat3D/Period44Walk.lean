import SlabHeat3D.Period44Steps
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
local notation "Root" => Matrix S S ℝ
variable {ν : ℝ}

local notation "P₀" => barePeriodic ν n M

open Fin.CommRing Matrix

def stepWeight44 (ν : ℝ) := 1/(ν^2+6)
def stepRatio44 (ν : ℝ) := 6*stepWeight44 ν

theorem step44_ratio (p : 0<ν) : 0≤stepRatio44 ν ∧ stepRatio44 ν<1 := by
  unfold stepRatio44 stepWeight44
  rw [←mul_div_assoc,mul_one]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos p])⟩

/-- Keep the six directed steps even when short periods identify neighbors. -/
def walk44 (ν : ℝ) : Root :=
  let a := stepWeight44 ν
  move44 (1,0,0) a+move44 (-1,0,0) a+
    move44 (0,1,0) a+move44 (0,-1,0) a+
    move44 (0,0,1) a+move44 (0,0,-1) a

def paths44 (ν : ℝ) : ℕ → Root
  | 0 => move44 0 0
  | k+1 => move44 0 (stepWeight44 ν)+walk44 ν*paths44 ν k

theorem fixed44_paths (ν : ℝ) (k : ℕ) : Fixed44 (fun _ _ => paths44 ν k) := by
  have w : Fixed44 (fun _ _ => walk44 ν) := by
    unfold walk44
    dsimp only
    repeat' first | apply fixed44_add | apply fixed44_move
  induction k with
  | zero => exact fixed44_move 0 0
  | succ k ih => exact fixed44_add (fixed44_move _ _) (fixed44_mul w ih)

theorem move44_action (d : RelativeStep) (c : ℝ) (x : Field n M) (i : S) :
    ((move44 d c) *ᵥ x) i=c*x (i+wrapStep n M d) := by
  simp [mulVec,dotProduct,move44,ite_mul]

/-- Neumann recursion for the bare periodic inverse, directly from the
three cyclic differences. No limiting identification enters this equality. -/
theorem walk44_inverse (p : 0<ν) :
    P₀⁻¹=move44 0 (stepWeight44 ν)+walk44 ν*P₀⁻¹ := by
  have u := (P₀).isUnit_iff_isUnit_det.mp (bare_periodic_positive (n:=n) (M:=M) p).isUnit
  ext i j
  let x := P₀⁻¹ *ᵥ Pi.single j 1
  have e : (P₀ *ᵥ x) i=(Pi.single j 1 : Field n M) i := by
    dsimp only [x]
    rw [mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]
  have a : x i=((move44 0 (stepWeight44 ν)) *ᵥ (Pi.single j 1 : Field n M)) i+
      (walk44 ν *ᵥ x) i := by
    simp only [walk44,add_mulVec,Pi.add_apply,move44_action]
    have z : wrapStep n M 0=0 := by simp [wrapStep]
    rw [z,add_zero,←e,barePeriodic,torus_hartree_stencil]
    simp [stepWeight44,cycleDifference,sub_eq_add_neg,normalUnit,yUnit,zUnit,wrapStep,
      show (0:Face M)=(0,0) from rfl]
    field_simp
    ring
  dsimp only [x] at a
  rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one,mulVec_single_one] at a
  exact a

end
end SlabHeat3D.EulerSum
