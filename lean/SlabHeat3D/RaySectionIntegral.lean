import SlabHeat3D.RaySections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {ρ : Measure α} {σ : Measure β} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
local notation "K" => Lp ℂ 2 σ

/-- Identify the Bochner integral in (113) by testing against L².
The representative of each section is only used almost everywhere. -/
theorem ray_section_integral {f : α × β → ℂ} (m : MemLp f 2 (ρ.prod σ))
    {Y : α → K} (i : Integrable Y ρ)
    (e : ∀ᵐ a ∂ρ,⇑(Y a) =ᵐ[σ] fun b => f (a,b))
    {g : β → ℂ} (u : MemLp g 2 σ) (v : ∀ b,g b=∫ a,f (a,b) ∂ρ) :
    u.toLp _=∫ a,Y a ∂ρ := by
  apply ext_inner_left ℂ
  intro z
  have w := (Lp.memLp z).comp_snd ρ
  let F := fun a b => ⟪z b,f (a,b)⟫_ℂ
  have h : Integrable (Function.uncurry F) (ρ.prod σ) :=
    (w.norm.integrable_mul m.norm).mono'
      (w.aestronglyMeasurable.inner m.aestronglyMeasurable)
      (ae_of_all _ fun q => norm_inner_le_norm (𝕜:=ℂ) (z q.2) (f q))
  rw [←integral_inner i,L2.inner_def]
  refine Eq.trans (b:=∫ b,∫ a,F a b ∂ρ ∂σ) ?_
    ((integral_integral_swap (f:=F) h).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [u.coeFn_toLp,(m.integrable (by norm_num)).prod_left_ae] with b t j
    rw [t,v]
    exact (integral_inner j (z b)).symm
  · apply integral_congr_ae
    filter_upwards [e] with a t
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [t] with b d
    rw [d]

end
end SlabHeat3D
