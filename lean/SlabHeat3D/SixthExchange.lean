import SlabHeat3D.CombinedLate
import SlabHeat3D.SixthReadChange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Quad" => J → J → ℂ

def lower148 (V : Root) (ν ε T : ℝ) (A : ℝ → Quad) (η : ℝ) :=
  correction148 V ν ε T (η/n) (returnSixSlots V (A η) T (η/n))

def time148 (T : ℝ) (A : ℝ → Quad) :=
  signedTimeDensity (M:=M) p zero_le_one a s (fun _ => 1) (fun η => halfSlots (A η)) T

/-- Exchange time and frequency for the true sixth term. Keep the
two lower corrections together in the signed integral required by (154). -/
theorem exchange148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (A : ℝ → Quad)
    (h : ∀ η,ReturnInput (A η))
    (late : ∀ v,LatePhaseZero (fun _ => 1) n T (fun η => halfSlots (A η) v))
    (i : Integrable (fun η : ℝ => sixthRead U ν ε T (η/n) (A η))) :
    IntegrableOn (time148 p a s T A) (Icc 0 T) ∧ Integrable (lower148 U ν ε T A) ∧
    (∫ η : ℝ,sixthRead U ν ε T (η/n) (A η))=
      (∫ t in Icc 0 T,time148 p a s T A t)+(∫ η,lower148 U ν ε T A η) := by
  let f := fun η : ℝ => sixthRead U ν ε T (η/n) (A η)
  let g := densityFrequency p zero_le_one a s T (fun _ => 1) (fun _ => 1)
    (fun η => halfSlots (A η))
  have e : f=g+lower148 U ν ε T A := funext (source148_density p a s A h hn ht)
  obtain ⟨j,k,b⟩ := time_density_identity p zero_le_one a hn s (fun _ => 1)
    (fun η => halfSlots (A η)) ht late (memLp_const (1:ℂ))
  simp only [one_mul] at k b
  have u : Integrable (lower148 U ν ε T A) := by
    rw [←add_sub_cancel_left g (lower148 U ν ε T A),←e]
    exact i.sub j
  refine ⟨k,u,?_⟩
  change (∫ η,f η)=_
  rw [e,integral_add' j u]
  exact congrArg (· + _) b

theorem total148_sign (w : Fin (n+1) → ℂ) (z δ B η : ℝ) {T : ℝ}
    (β : FixedProduct T → 𝓢(ℝ,ℂ)) (l : List (FixedProduct T)) :
    ReturnInput (totalInput U w z δ B η β l) := by
  have f : ReturnInput (faceHessian U (η/n)) :=
    ⟨face_hessian_symmetric _ _,face_hessian_mirror p a s _⟩
  exact (f.scale _).add ((bulk_sum_sign p a s w β B η l).scale _)

end
end SlabHeat3D.EulerSum
