import SlabHeat3D.Transfer44Blocks
import SlabHeat3D.Transfer44Inverse
import SlabHeat3D.Transfer44Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ

theorem translates44.move {A : ∀ n,Sqₙ n} {K : ℝ} (h : translates44 A K) :
    translates44 (fun n => moveRows44 (A n)) K := by
  refine ⟨h.1,fun d hd => ?_⟩
  obtain ⟨ι,f,P,b⟩ := h.2 d hd
  refine ⟨ι,f,moveMode44 ∘ P,?_⟩
  filter_upwards [b] with n q
  rw [move44_board]
  exact move44_approx q

theorem translates44.switch {A : ∀ n,Sqₙ n} {K : ℝ} (h : translates44 A K) :
    exchanges44 (fun n => switch44 (A n)) K := by
  refine ⟨h.1,fun d hd => ?_⟩
  obtain ⟨ι,f,P,b⟩ := h.2 (d/2) (half_pos hd)
  refine ⟨ι × Bool,inferInstance,switchTerms44 P,switch44_symbol P,?_⟩
  filter_upwards [b] with n q
  rw [switch44_board]
  simpa only [mul_div_cancel₀ d (by norm_num : (2:ℝ)≠0)] using switch44_approx q

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- Both (93) diagonals that occur in the ordered position contraction
of R14 (125), after undoing all three finite translation approximations. -/
theorem transfer44_both (hm : Tendsto m atTop atTop) {A : ∀ n,Sqₙ n} {K : ℝ}
    (h : translates44 A K) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
      Tendsto (fun n => rms44 (pairBoard44 (W n) (n*t) (complexChart (W n)⁻¹)
        (complexChart (W n)⁻¹) (switch44 (complexChart (W n)⁻¹)))) atTop (𝓝 0) ∧
      Tendsto (fun n => rms44 (pairBoard44 (W n) (n*t) (complexChart (W n)⁻¹)
        (moveRows44 (A n)) (switch44 (complexChart (W n)⁻¹)))) atTop (𝓝 0) := by
  have c := transfer44_inverse (m:=m) p a s scale
  exact (transfer44_limit p a s scale hm c c c.switch T).and
    (transfer44_limit p a s scale hm c h.move c.switch T)

end
end SlabHeat3D.EulerSum
