import SlabHeat3D.Tail200Linear
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

variable (B : ℝ)
local notation "R" => growingWindows B n
local notation "T" => B*(n:ℝ)

/-- Signed difference before any replacement of the retained layers.
There are q terms from l = 2 through L = q+1. -/
def gap200 (q : ℕ) (η : ℝ) (x : ComplexSlots J 2) :=
  appellStart p zero_le_one a (η/n) s R (fun _ => 1) x T-
    retainedRead p zero_le_one a s (η/n) T R (fun _ => 1) x q

def LinearGap200 (q : ℕ) : Prop :=
  ∀ η,∃ f : ComplexSlots J 2 →ₗ[ℂ] ℂ,∀ x,gap200 p a s B q η x=f x

/-- Use the signed identity before the frequency integral. In particular
the terminal evaluations are still present when combining the inputs. -/
theorem linear_gap200 (hn : 0<n) (hb : 0<B) {c C D : ℝ}
    (control : LayerControl U D c)
    (sched : SourceSchedule R (fun _ => 1) D (windowCount n+1))
    (deg : SourceDegreeBudget ν 1 ε C (windowCount n+1))
    {q : ℕ} (le : q≤windowCount n) : LinearGap200 (n:=n) (M:=M) p a s B q := by
  intro η
  have ht : 0≤T := by positivity
  choose y h using layer200_linear U R (η/n)
  let i := (grade200 p a s hn ht (η/n)).comp ((complexRaiseMap U⁻¹).comp (y (q+1)))
  let z := fun j => ((ε:ℂ)^j*(portPhase (η/n) T/(Vol:ℂ))) •
    ((gradeEndpointMap p zero_le_one a hn U T).comp (y (j+1+1)))
  refine ⟨(ε:ℂ)^q • i-∑ j ∈ range q,z j,fun x => ?_⟩
  have e := retained_read_identity p zero_le_one a hn s (η/n) T R (fun _ => 1) x
    ht control sched deg le
  rw [gap200,eq_sub_of_add_eq e,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,LinearMap.sum_apply]
  congr 1
  · unfold i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h]
    rfl
  unfold terminalSum
  rw [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j _
  dsimp only [z,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply]
  rw [h]
  unfold terminalRead
  rw [mul_assoc ((ε:ℂ)^j) (_ / _),div_mul_eq_mul_div]
  rfl

end
end SlabHeat3D.EulerSum
