import SlabHeat3D.MeanTime
import SlabHeat3D.MeanTotal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "Rootₙ" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "Kₙ" => fun n (s : 3*ε n<ν^4) => physicalHartree n (m n) p zero_le_one (a n) s
variable {B : ℝ}

/-- R17 (151) and its use on the leading same-site term of K₂.
The first clause retains the original volume. In the next two clauses
y,z are the surviving labels. The lower cut may move with the board. -/
def Result151 (B : ℝ) (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n) : Prop :=
  let mean := fun n η v w (t : ℝ) =>
    if s : 3*ε n<ν^4 then
      let V := W n s
      (∑ i,‖deriv (primitive150 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
        (F n (ε n) V η) v w i) (n*t)/(ε n:ℂ)‖^2)/slabVolume n (m n)
    else 0
  let size := fun n η v w y z L =>
    if s : 3*ε n<ν^4 then
      let V := W n s
      size44 (main151 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
        (F n (ε n) V η) v w y z L (B*n) (η/n))
    else 0
  (∀ η,∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) B),∀ v w,v<w →
    Tendsto (fun n => mean n η v w t) atTop (𝓝 0)) ∧
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ η v w y z L,0≤L →
    size n η v w y z L≤C*(ε n*n)) ∧
  ∀ η v w,v<w → ∀ y z (L : ℕ → ℝ), (∀ n,0≤L n) →
    Tendsto (fun n => size n η v w y z (L n)/(ε n*n)) atTop (𝓝 0)

/-- Transport a statement on an eventually identical board. Both the
root and its stiffness are formed at the same coupling. -/
theorem board151_eq {n : ℕ} {e f : ℝ} (a : 0≤e) (b : 0≤f) (s : 3*e<ν^4)
    (h : e=f) (G : ℝ → Rootₙ n → Rootₙ n → ℝ) :
    G e (hartreeEnergyRoot n (m n) p zero_le_one a s)
      (physicalHartree n (m n) p zero_le_one a s)=
    if t : 3*f<ν^4 then G f (hartreeEnergyRoot n (m n) p zero_le_one b t)
      (physicalHartree n (m n) p zero_le_one b t) else 0 := by
  subst f
  rw [dif_pos s]

end
end SlabHeat3D.EulerSum
