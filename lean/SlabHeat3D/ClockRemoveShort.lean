import SlabHeat3D.ClockFixedWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 (54) at one frequency l and one kinetic record duration q. -/
def clockCollision (ν : ℝ) (p : 0<ν) (ℓ q l : ℝ) :=
  -(∫ X in (0:ℝ)..1,regularCollisionForm ν p
    (fun w => faceImpactSymbol ν ℓ l q (X,w) true)
    (fun w => faceImpactSymbol ν ℓ l q (X,w) false))

/-- Integrate the transferred (41) bound using the R5 time-cut
estimate with no oscillation. The position average stays inside. -/
theorem averaged_short_bound {ν ℓ : ℝ} (p : 0<ν) (hl : 0≤ℓ) :
    ∃ D : ℝ,∀ (j : ℕ) (q l : ℝ),‖averagedShort ν ℓ j q l‖≤D := by
  obtain ⟨C,c,b⟩ := averaged_four_decay p
  refine ⟨12*C,?_⟩
  intro j q l
  have t := record_time_cut (t := (j:ℝ)) (T := 0) le_rfl (by positivity) c.le 0
    (averaged_four_cont p ℓ l q) (fun u hu => b ℓ hl l q u hu.1)
  rw [averagedShort,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤j)]
  simpa [portPhase] using t

theorem averaged_short_limit {ν ℓ : ℝ} (p : 0<ν) (hl : 0≤ℓ) (q l : ℝ) :
    Tendsto (fun j : ℕ => averagedShort ν ℓ j q l) atTop (𝓝 (clockCollision ν p ℓ q l)) := by
  have a := intervalIntegral_tendsto_integral_Ioi 0 (averaged_time_integrable p hl l q)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [(first_collision_local_form p hl l q).2] at a
  exact a.congr fun j => intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤j)

/-- R6 §5, second limit. At this stage the board size has already
gone to infinity, so the two y endpoints are fixed. -/
theorem clock_remove_short {ν ℓ : ℝ} (p : 0<ν) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (α : ℝ) {a b : ℝ} (h : a≤b) :
    Tendsto (fun j : ℕ => (ℓ:ℂ)*clockBand a b α (averagedShort ν ℓ j)) atTop
      (𝓝 ((ℓ:ℂ)*clockBand a b α (clockCollision ν p ℓ))) := by
  obtain ⟨_,d⟩ := averaged_short_bound p hl.le
  exact (clock_band_limit h (fun _ => h) tendsto_const_nhds tendsto_const_nhds α
    (fun j : ℕ => averaged_short_measurable p ε m he scale hm j) d
    (averaged_short_limit p hl.le)).const_mul _

end
end SlabHeat3D
