import SlabHeat3D.RayShortOutput
import SlabHeat3D.RayShortTime
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "μ" => cellLaw.prod waveLaw
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

theorem ray_short_integrable {L : ℝ} {a : ℕ → Field₀} {f : Field₀} (h : RayShortLimit L a f) :
    ∀ᵐ x ∂μ,IntegrableOn (fun t => f t x) (Ioc 0 L) := by
  obtain ⟨C,_,b⟩ := h.bound
  filter_upwards [ray_cell_frame,h.limit] with x hx l
  have v : ∀ᵐ t ∂volume.restrict (Ioc 0 L),Tendsto (fun n => a n t x) atTop (𝓝 (f t x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact l t ⟨ht.1.le,ht.2⟩
  have m := aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
    ((h.cont n).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) v
  apply (integrable_const C).mono' m
  filter_upwards [ae_restrict_mem measurableSet_Ioc,v] with t ht u
  exact le_of_tendsto' u.norm (fun n => b n t ⟨ht.1.le,ht.2⟩ x hx)

/-- The diagonal of the integrated matrix is the integral of the
original branch, including for discontinuous rays. -/
theorem ray_diagonal_time {ν L : ℝ} (hν : 0<ν) {a : ℕ → Sym} {f : Sym}
    (h : RayMatrixLimit L (fun n _ => a n) (fun _ => f)) :
    ∀ᵐ x ∂μ,
      (∀ i j,IntegrableOn (fun t => bareOutputSymbol ν f t x i j) (Ioc 0 L)) ∧
      IntegrableOn (fun t => bareDiagonal ν f t x) (Ioc 0 L) ∧
      barePolarRead (bareIntegralSymbol ν L f) true x=∫ t in Ioc 0 L,bareDiagonal ν f t x := by
  have v := ray_short_output hν h
  have d := ray_short_polar v
  have c (n i j) : Continuous (fun x => a n x i j) :=
    ((h i j).cont n).comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)
  have b := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ray_short_integrable (v i j)))
  have k := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => (ray_short_time (v i j)).limit))
  filter_upwards [b,k,ray_short_integrable d,(ray_short_time d).limit] with x bx kx p t
  refine ⟨bx,p,?_⟩
  have u : Tendsto (fun n => barePolarRead (bareIntegralSymbol ν L (a n)) true x) atTop
      (𝓝 (barePolarRead (bareIntegralSymbol ν L f) true x)) := by
    unfold barePolarRead bareIntegralSymbol
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      ((kx i j).const_mul _).mul_const _
  simp_rw [bare_diagonal_time hν L (c _) x] at u
  exact tendsto_nhds_unique u t

end
end SlabHeat3D
