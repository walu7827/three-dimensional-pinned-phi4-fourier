import SlabHeat3D.LateLayer
import SlabHeat3D.LinearGradeEndpoint
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "P" => truePair (n:=n) (M:=M) ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "O" => physicalGrade hν hg he U

variable {b : ℝ → ℂ} {K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2}
    (R : ℕ → ℝ) {w : ℝ → ℂ}

theorem late_linear {ι : Type*} [Fintype ι] {N : ℝ} {f : ℝ → ι → ℂ}
    (h : ∀ i,LatePhaseZero b N T (fun η => f η i)) (A : (ι → ℂ) →ₗ[ℂ] ℂ) :
    LatePhaseZero b N T (fun η => A (f η)) := by
  classical
  rw [show (fun η => A (f η))=fun η => ∑ i,A (Pi.single i 1)*f η i from
    funext fun η => linear_coordinates A (f η)]
  exact late_phase_sum univ _ fun i _ => (h i).scale _

include hn in
/-- The final time T adds to all earlier nonnegative times. This
cancels the endpoint after integration, even for size-dependent depth. -/
theorem terminal_cancellation
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) (j : ℕ) :
    let z := fun η => b η*terminalRead hν hg he (η/n) hs R w (K η) T j
    Integrable z ∧ (∫ η,z η)=0 := by
  let u := fun η => layerY U R (paperWeights R w (η/n)) (K η) (j+1)
  let v := fun η => P (O (u η)) T
  have a : LatePhaseZero b n T v :=
    late_linear (late_iterates U R hw h (j+1)) (gradeEndpointMap hν hg he hn U T)
  have eq (η : ℝ) : b η*terminalRead hν hg he (η/n) hs R w (K η) T j=
      portPhase (η/n) T*(b η*v η)/(V:ℂ) := by
    unfold terminalRead v u
    ring
  dsimp only
  simp_rw [eq]
  exact ⟨(phase_integrable a.integrable n T).div_const _,
    by rw [integral_div,a.zero T le_rfl,zero_div]⟩

include hn in
theorem terminal_sum_cancellation
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) (k : ℕ) :
    let z := fun η => b η*terminalSum hν hg he (η/n) hs R w (K η) T k
    Integrable z ∧ (∫ η,z η)=0 := by
  have a := terminal_cancellation hν hg he hn hs R hw h
  let f := fun (i : ℕ) (η : ℝ) =>
    (ε:ℂ)^i*(b η*terminalRead hν hg he (η/n) hs R w (K η) T (i+1))
  have g (i) : Integrable (f i) := (a (i+1)).1.const_mul _
  have e (η : ℝ) : b η*terminalSum hν hg he (η/n) hs R w (K η) T k=
      ∑ i ∈ range (k-1),f i η := by
    rw [terminalSum,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  dsimp only
  simp_rw [e]
  refine ⟨integrable_finset_sum _ (fun i _ => g i),?_⟩
  rw [integral_finset_sum _ (fun i _ => g i)]
  apply sum_eq_zero; intro i _
  rw [show f i=fun η => (ε:ℂ)^i*
    (b η*terminalRead hν hg he (η/n) hs R w (K η) T (i+1)) from rfl,
    integral_const_mul,(a (i+1)).2,mul_zero]

end
end SlabHeat3D
