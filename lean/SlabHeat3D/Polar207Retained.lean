import SlabHeat3D.Polar207Integral
import SlabHeat3D.Polar207Join
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)
variable (hl : 0<ℓ)

include scale hd aspect hg hl in
/-- R23 §6, the fixed retained layer in (210). This includes the initial
fourth term at j=0 and the descent from j+2 even for the last retained
layer. The two omitted top terms and the outer limit are separate. -/
theorem retained_fades207 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Fades128 (fun n η => if s : 3*ε n<ν^4 then
      retained207 p (a n) s B η (x₀ n s β l η) j else 0) := by
  refine ((r23_203 p a scale hd aspect g hg hl ha d hB β inv l j).add
    (correction_fades207 p a scale hd aspect g hg hl ha d hB β inv l j)).congr ?_
  filter_upwards [fourth_boards p a scale] with n q η
  obtain ⟨s,hn⟩ := q
  simp only [dif_pos s]
  exact retained_eq207 p (a n) s hn (d.le.trans hB) η _ j

end
end SlabHeat3D.EulerSum
