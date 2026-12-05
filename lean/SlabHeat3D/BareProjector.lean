import SlabHeat3D.BareFrameDiagonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "Mat" => Matrix Bool Bool ℂ

def bareProjector (s : Bool) : Mat :=
  of fun i j => energyPolar s i*conj (energyPolar s j)

local notation "P" => bareProjector

theorem bare_projector_sum : P true+P false=1 := by
  ext i j
  simpa only [Fintype.sum_bool,add_apply,bareProjector,of_apply,one_apply] using polar_pair i j

theorem bare_projector_star (s : Bool) : (P s)ᴴ=P s := by
  ext i j
  simp [bareProjector,mul_comm]

theorem bare_projector_transpose (s : Bool) : (P s)ᵀ=P (!s) := by
  have h (i : Bool) : energyPolar (!s) i=conj (energyPolar s i) := by
    cases s <;> cases i <;> simp [energyPolar]
  ext i j
  simp [bareProjector,h,mul_comm]

theorem bare_projector_mul (s t : Bool) : P s*P t=if t=s then P s else 0 := by
  ext i j
  have e : (P s*P t) i j=energyPolar s i*(∑ k,conj (energyPolar s k)*energyPolar t k)*
      conj (energyPolar t j) := by
    rw [mul_apply,mul_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    simp only [bareProjector,of_apply]
    ring
  rw [e,polar_inner]
  split <;> subst_vars <;> simp [bareProjector]

theorem bare_projector_read (A : PacketPoint → Mat) (x : PacketPoint) (s : Bool) :
    P s*A x*P s=barePolarRead A s x • P s := by
  ext i j
  simp only [mul_apply,smul_apply,smul_eq_mul,bareProjector,of_apply,barePolarRead,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

theorem bare_projector_split (A : PacketPoint → Mat)
    (e : ∀ x i j,A (reverseWave x) j i=A x i j) (x : PacketPoint) :
    A x-of (branchMatrix (barePolarRead A true) x)=P true*A x*P false+P false*A x*P true := by
  have d : of (branchMatrix (barePolarRead A true) x)=P true*A x*P true+P false*A x*P false := by
    rw [bare_projector_read,bare_projector_read,bare_polar_reverse e]
    ext i j
    simp [branchMatrix,polarSymbol,branchAmplitude,reverseWave,bareProjector,mul_assoc]
  have b : (P true+P false)*A x*(P true+P false)=A x := by rw [bare_projector_sum,one_mul,mul_one]
  simp only [add_mul,mul_add] at b
  rw [d,sub_eq_iff_eq_add]
  exact b.symm.trans (by abel)

end
end SlabHeat3D
