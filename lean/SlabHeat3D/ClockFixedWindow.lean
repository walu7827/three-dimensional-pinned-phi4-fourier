import SlabHeat3D.ClockShortIntegral
import SlabHeat3D.ClockBandAverage
import SlabHeat3D.ClockRescaling
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

theorem clock_transverse_growth {A : ℝ} (ha : 0≤A) (m : ℕ → ℕ)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) : Tendsto m atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have p : 0<A+1 := by positivity
  apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (inv_pos.mpr p))
  filter_upwards [aspect] with n h
  rw [←div_eq_inv_mul,div_le_iff₀ p]
  nlinarith [show 0≤(m n:ℝ) by positivity]

theorem clock_size_factor {ℓ : ℝ} {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    Tendsto (fun n => ε n^2*((n:ℝ)+1)) atTop (𝓝 ℓ) := by
  have v := scale.add ((flight_coupling_limits he scale).1.pow 2)
  simp only [zero_pow (by decide : 2≠0),add_zero] at v
  exact v.congr fun n => by ring

/-- The finite-board term in (42), expressed in y=zt. -/
def boardClockWindow (n M : ℕ) [NeZero M] {ν ε : ℝ} (p : 0<ν) (he : 0≤ε)
    (α δ b U : ℝ) :=
  let z := α*ε^2
  ((ε^2*((n:ℝ)+1):ℝ):ℂ)*clockBand (z*(δ*n)) (z*(b*n)) α (clockShort n M p he U)

theorem board_clock_window_eq (n M : ℕ) [NeZero M] {ν ε α U : ℝ}
    (p : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hz : 0<α*ε^2)
    (δ b : ℝ) (hU : 0≤U) :
    boardClockWindow n M p he α δ b U=
      ((ε^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage (α*ε^2) (δ*n) (b*n)
        (periodicInner ν (hartreeEnergyRoot n M p oneSpring he hs) U) := by
  rw [record_average_rescale hz]
  unfold boardClockWindow clockBand frequencyMean
  simp_rw [periodic_inner_rescale n M p he hs hU]
  rfl

/-- R6 §5, first limit at fixed U. The transverse scale can vary
along the original slab sequence. No rate in l or in u is required. -/
theorem board_clock_window_limit {ν α δ b ℓ : ℝ} (p : 0<ν) (hα : 0<α)
    (hb : δ≤b) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (U : ℝ) :
    Tendsto (fun n => boardClockWindow n (m n) p (he n) α δ b U) atTop
      (𝓝 ((ℓ:ℂ)*clockBand (α*δ*ℓ) (α*b*ℓ) α (averagedShort ν ℓ U))) := by
  have ends (a : ℝ) : Tendsto (fun n : ℕ => α*ε n^2*(a*n)) atTop (𝓝 (α*a*ℓ)) :=
    (scale.const_mul (α*a)).congr fun n => by ring
  have order (n : ℕ) : α*ε n^2*(δ*n)≤α*ε n^2*(b*n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  obtain ⟨D,d⟩ := clock_short_bound p U
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (clock_size_factor he scale)).mul
    (clock_band_limit (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) hl.le)
      order (ends δ) (ends b) α
      (fun n => clock_short_measurable n (m n) p (he n) U)
      (fun n => d n (m n) (he n)) (clock_short_limit p ε m he scale hm U))

end
end SlabHeat3D
