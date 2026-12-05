import SlabHeat3D.SourceTraceLimit
import SlabHeat3D.MovingWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

theorem source_trace_measurable (V : Matrix (Site n M) (Site n M) ℝ) (H : J → J → ℂ) :
    Measurable (fun η : ℝ => reversedQuadraticTrace (faceHessian V (η/n)) H) := by
  have a (i j : J) : Measurable (fun η : ℝ => faceHessian V (η/n) i j) := by
    apply measurable_slice
    have c (i : J) (o : BathPort M) :
        Continuous (fun z : ℝ × ℝ => (fullFaceTrace V (z.2+0) i o : ℂ)) :=
      Complex.continuous_ofReal.comp ((coefficient_cont V i _).comp (continuous_snd.add continuous_const))
    apply Continuous.measurable
    exact (show Continuous (fun z : ℝ × ℝ => portPhase (z.1/n) z.2) by
      unfold portPhase; fun_prop).mul (continuous_finset_sum _ fun o _ =>
        continuous_finset_sum _ fun p _ => ((c i o).mul continuous_const).mul (c j p))
  apply measurable_const.mul
  apply measurable_const.smul
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (a i j)).mul measurable_const

variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
include scale hl

include hm
/-- R13 after (113). Pass to the limit under the frequency integral.
The two time-domain identifications are separate steps. -/
theorem source_frequency_integral (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {f : PacketPoint → ℂ} (c : Continuous f) {β : ℝ → ℂ} (ib : Integrable β) :
    Tendsto (fun n => ∫ η,β η*reversedQuadraticTrace (faceHessian (U n) (η/n))
      (packetHessian (wrappedWindow g n) f)) atTop
      (𝓝 (∫ η,β η*backwardSource ν ℓ η f)) := by
  obtain ⟨G,b⟩ := packet_symbol_bounded c
  refine tendsto_integral_filter_of_dominated_convergence (fun η => ‖β η‖*(G/2))
    (Eventually.of_forall fun n => ib.aestronglyMeasurable.mul
      (source_trace_measurable _ _).aestronglyMeasurable) ?_ (ib.norm.mul_const _)
    (Eventually.of_forall fun η =>
      (source_trace_limit hν he hs scale hl hm g hg c η).const_mul _)
  filter_upwards [wrapped_unit g hg] with n hu
  filter_upwards with η
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (source_trace_bound hν (he n) (hs n) hu c b _) (norm_nonneg _)

end
end SlabHeat3D
