import SlabHeat3D.Opposite44Frame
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
variable (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun x : ℝ => (𝓕 g) x)) (hn : (∫ x,‖g x‖^2)=1)

include scale hg hn

/-- First discard exceptional times for each starting point. Joint
measurability then permits a single null set of times for the frame mean. -/
theorem opposite44_average (hm : Tendsto m atTop atTop) (swap : swaps44 F) (B : ℝ) :
    ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),
      Tendsto (fun n => ∫ q,frameOverlap44 L R F (W n) (wrappedWindow g n) a q ∂frameLaw)
        atTop (𝓝 0) := by
  let f := fun n => frameOverlap44 L R F (W n) (wrappedWindow g n)
  have c (n) : Measurable (fun z : ℝ × FrameSpace => f n z.1 z.2) :=
    opposite44_measurable L R F _ _
  have lim : ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),∀ᵐ q ∂frameLaw,
      Tendsto (fun n => f n a q) atTop (𝓝 0) := by
    apply (Measure.ae_ae_comm (p:=fun a q => Tendsto (fun n => f n a q) atTop (𝓝 0))
      (measurableSet_tendsto _ c)).mpr
    filter_upwards [frame_grid_limit hm,frame_nongrazing] with q point wave
    obtain ⟨hx,hr,hy,hz⟩ := point
    obtain ⟨k,eq,hk⟩ := wave
    have d := ae_all_iff.mpr (fun s => opposite44_point L R F hν he hs scale g hg hn
      (fun n => cellFace (m n) q) hy hz s hk hx hr swap B)
    filter_upwards [d] with a h
    simpa only [f,frameOverlap44,sample44,frameLabel,eq,sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun s _ => h s)
  obtain ⟨C,b⟩ := overlapRead44_bound L R F
  filter_upwards [lim,ae_restrict_mem measurableSet_Ioc] with a h ha
  have bound : ∀ᶠ n in atTop,∀ᵐ q ∂frameLaw,‖f n a q‖≤∑ _s : Bool,C := by
    filter_upwards [wrapped_unit g hn] with n w
    refine Eventually.of_forall fun q => ?_
    unfold f frameOverlap44 sample44
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s _
    simp only [overlapRead44]
    rw [Real.norm_of_nonneg (overlap44_nonneg _ _)]
    exact b n (m n) hν (he n) (hs n) _ (mul_nonneg (Nat.cast_nonneg _) ha.1.le) _ w _
  have d := tendsto_integral_filter_of_dominated_convergence (μ:=frameLaw) (F:=fun n => f n a)
    (f:=fun _ => (0:ℝ)) (fun _ => ∑ _s : Bool,C)
    (Eventually.of_forall fun n => ((c n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    bound (integrable_const _) h
  rw [integral_zero] at d
  exact d

end
end SlabHeat3D.EulerSum
