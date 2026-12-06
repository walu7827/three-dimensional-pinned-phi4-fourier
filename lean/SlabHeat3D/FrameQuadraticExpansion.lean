import SlabHeat3D.CollisionCriticalGraph
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def frameStep (v : Fin 3 → WaveOffsets) (x : MorsePoint) := ∑ i,x.2 i • v i

def frameForm (Q : Fin 3 → Fin 3 → MorsePoint → ℝ) (x : MorsePoint) :=
  ∑ i,∑ j,x.2 i*x.2 j*Q i j x

/-- Exact second-order increment along the three chosen directions.
Keeping the full linear part here permits cancellation across the four legs. -/
def FrameExpansion (f : WaveOffsets → ℝ) (b : MorsePoint → WaveOffsets)
    (v : Fin 3 → WaveOffsets) : Prop :=
  ContDiff ℝ ⊤ f ∧ ∃ Q : Fin 3 → Fin 3 → MorsePoint → ℝ,
    (∀ i j,ContDiffAt ℝ ⊤ (Q i j) 0) ∧ (∀ i j x,Q i j x=Q j i x) ∧
    (∀ i j,Q i j 0=fderiv ℝ (fderiv ℝ f) 0 (v i) (v j)/2) ∧
    ∀ᶠ x in 𝓝 0,f (b x+frameStep v x)-f (b x)-fderiv ℝ f (b x) (frameStep v x)=frameForm Q x

theorem frame_expansion_sub {f g : WaveOffsets → ℝ} {b : MorsePoint → WaveOffsets}
    {v : Fin 3 → WaveOffsets} (a : FrameExpansion f b v) (d : FrameExpansion g b v) :
    FrameExpansion (f-g) b v := by
  obtain ⟨s,Q,c,h,e,t⟩ := a
  obtain ⟨r,P,l,j,k,u⟩ := d
  have m (x) := fderiv_sub (s.differentiable (by simp) x) (r.differentiable (by simp) x)
  refine ⟨s.sub r,fun i j x => Q i j x-P i j x,fun i j => (c i j).sub (l i j),
    fun i y x => congrArg₂ (·-·) (h i y x) (j i y x),fun i y => ?_,?_⟩
  · have a := s.fderiv_right (m:=⊤) le_top
    have d := r.fderiv_right (m:=⊤) le_top
    dsimp only
    rw [e,k,show fderiv ℝ (f-g)=fderiv ℝ f-fderiv ℝ g from funext m,
      fderiv_sub (a.differentiable (by simp) 0) (d.differentiable (by simp) 0)]
    simp only [ContinuousLinearMap.sub_apply,sub_div]
  · filter_upwards [t,u] with x hx hy
    rw [m]
    simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply,frameForm,mul_sub,
      Finset.sum_sub_distrib] at hx hy ⊢
    linear_combination hx-hy

end
end SlabHeat3D
