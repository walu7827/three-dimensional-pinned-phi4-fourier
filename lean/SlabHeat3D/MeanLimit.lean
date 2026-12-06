import SlabHeat3D.MeanWeights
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
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
local notation "Kₙ" => fun n => physicalHartree n (m n) p zero_le_one (a n) (s n)
variable {B : ℝ}

local notation "rₙ" => fun n => rate151 (W n) (Kₙ n) (gap149 (W n) ν (ε n)) (ε n)
include scale

include a in
theorem positive151 (hl : 0<ℓ) : ∀ᶠ n in atTop,0<ε n := by
  filter_upwards [scale.eventually (lt_mem_nhds hl)] with n h
  exact (a n).lt_of_ne fun e => by simp [←e] at h

theorem right151_limit (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
    {A : ∀ n : ℕ,ℝ → Sqₙ n} (h : Reads151 W ν ε B A) (η : ℝ) (w : Fin 4) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),
      Tendsto (fun n => rms44 (pairBoard44 (W n) (n*t) (complexChart (W n)⁻¹)
        (right151 (W n) (A n η) w) (energyPair44 (W n) ν (ε n)))) atTop (𝓝 0) := by
  by_cases e : w=3
  · simp only [right151,if_pos e]
    exact h.2 η
  simp only [right151,if_neg e]
  have x := transfer44_inverse (m:=m) p a s scale
  obtain ⟨_,z⟩ := mixed44_exchange p a s scale hl hm
  exact transfer44_limit p a s scale hm x x z B

/-- (151) at fixed η. Keep the almost-everywhere time qualification
from the two packet reads, including the ordinary position pair. -/
theorem rms151_limit (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
    {A : ∀ n : ℕ,ℝ → Sqₙ n} (h : Reads151 W ν ε B A) (η : ℝ) {v w : Fin 4} (lt : v<w) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),
      Tendsto (fun n => siteRMS44 (rₙ n (A n η) v w (n*t))) atTop (𝓝 0) := by
  obtain ⟨d,k,b⟩ := h.1
  filter_upwards [right151_limit p a s scale hl hm h η w,ae_restrict_mem measurableSet_Ioc] with t u ht
  have z := ((flight_coupling_limits a scale).1.const_mul
    (6*longRows44 ν d^3*gapCost149 ν)).add u
  rw [mul_zero,zero_add] at z
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity) (coeff_nonneg _)) ?_ z
  filter_upwards [positive151 a scale hl,b] with n e f
  exact estimate151 p (a n) (s n) e k (f η) (mul_nonneg (Nat.cast_nonneg _) ht.1.le) lt

theorem time151_limit (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
    {A : ∀ n : ℕ,ℝ → Sqₙ n} (h : Reads151 W ν ε B A) (η : ℝ) {v w : Fin 4} (lt : v<w) :
    Tendsto (fun n => ∫ t in Ioc (0:ℝ) B,siteRMS44 (rₙ n (A n η) v w (n*t))) atTop (𝓝 0) := by
  obtain ⟨d,k,b⟩ := h.1
  let f := fun n (t : ℝ) => siteRMS44 (rₙ n (A n η) v w (n*t))
  have c (n) : Continuous (f n) :=
    (continuous151 p (a n) (s n) _ v w).comp (continuous_const.mul continuous_id)
  have m : ∀ᶠ n in atTop,∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),‖f n t‖≤major151 ν d := by
    filter_upwards [positive151 a scale hl,b] with n e g
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (show 0≤f n t from mul_nonneg (by positivity) (coeff_nonneg _))]
    exact bound151 p (a n) (s n) e k (g η) (mul_nonneg (Nat.cast_nonneg _) ht.1.le) v w
  have z := tendsto_integral_filter_of_dominated_convergence (F:=f) (f:=fun _ => (0:ℝ))
    (fun _ => major151 ν d) (Eventually.of_forall fun n => (c n).aestronglyMeasurable)
    m (integrable_const _) (rms151_limit p a s scale hl hm h η lt)
  rw [integral_zero] at z
  exact z

end
end SlabHeat3D.EulerSum
