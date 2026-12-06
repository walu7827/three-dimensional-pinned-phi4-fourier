import SlabHeat3D.Opposite44Average
import SlabHeat3D.Opposite44Weight
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (hν : 0<ν) {e : ℕ → ℝ} (he : ∀ n,0≤e n) (hs : ∀ n,3*e n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "W" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))

include scale

/-- R11 (94) at the fixed finite translation approximation in (96).
The exceptional set is independent of the choice of diagonal weights. -/
theorem opposite44_limit (hm : Tendsto m atTop atTop) (swap : swaps44 F) (B : ℝ) :
    ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),
      Tendsto (fun n => let E := evolutionMatrix (W n) (n*a); absDiag44 (board44 L*E*board44 F*(board44 R*E)ᵀ)) atTop (𝓝 0) := by
  obtain ⟨g,hg,hn⟩ := frame_envelope_exists
  filter_upwards [opposite44_average L (conjugateMode44 ∘ R) F hν he hs scale g hg hn hm swap B]
    with a h
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) slab_volume_pos.le) ?_ h
  filter_upwards [wrapped_unit g hn] with n w
  dsimp only
  rw [opposite44_bilinear]
  have b := opposite44_resolution w
    (board44 L*evolutionMatrix (W n) (n*a)*board44 F)
    (board44 (conjugateMode44 ∘ R)*evolutionMatrix (W n) (n*a))
  simp_rw [opposite44_packet] at b
  simpa only [frameOverlap44,sample44] using b

end
end SlabHeat3D.EulerSum
