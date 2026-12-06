import SlabHeat3D.LegFrameExpansion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {ν : ℝ} {k : FreeWaves} {E : CollisionFrame ν k} {g : MorseParameter → MorseVariable}

theorem collision_frame_expansion (p : 0<ν) {b : MorsePoint → WaveOffsets}
    (c : ContDiffAt ℝ ⊤ b 0) (o : b 0=0) (v : Fin 3 → WaveOffsets) :
    FrameExpansion (collisionChart ν k) b v := by
  have a (w : SlabWave) (A) := leg_frame_expansion p w A c o v
  rw [collision_chart_eq,show ∀ f g h j : WaveOffsets → ℝ,
    f+g-h-j=(f-h)-(j-g) from fun _ _ _ _ => by abel]
  exact frame_expansion_sub (frame_expansion_sub (a _ _) (a _ _))
    (frame_expansion_sub (a _ _) (a _ _))

/-- Exact moving quadratic form after translation by the critical graph.
At the center the matrix is diagonal with three nonzero entries. -/
theorem centered_collision_form (p : 0<ν) (h : CollisionCriticalGraph E g) :
    ∃ Q : Fin 3 → Fin 3 → MorsePoint → ℝ,
      (∀ i j,ContDiffAt ℝ ⊤ (Q i j) 0) ∧ (∀ i j x,Q i j x=Q j i x) ∧
      (∀ i j,Q i j 0=if i=j then E.weight i/2 else 0) ∧
      ∀ᶠ x in 𝓝 0,collisionChart ν k (centeredOffset E g x)=
        frameForm Q x+collisionChart ν k (graphOffset E g x.1) := by
  let b := fun x : MorsePoint => graphOffset E g x.1
  let v := fun i => E.coord (0,morseAxis i)
  have c : ContDiffAt ℝ ⊤ b 0 :=
    E.coord.contDiff.contDiffAt.comp 0 (contDiffAt_fst.prodMk (h.smooth.comp 0 contDiffAt_fst))
  have o : b 0=0 := by simp [b,graphOffset,h.zero]
  obtain ⟨_,Q,s,a,d,t⟩ := collision_frame_expansion (k:=k) p c o v
  refine ⟨Q,s,a,fun i j => ?_,?_⟩
  · rw [d]
    unfold v
    rw [E.diagonal]
    by_cases e : i=j <;> simp [morseAxis,Pi.single_apply,e,Ne.symm]
  · have f : Tendsto (Prod.fst : MorsePoint → MorseParameter) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt
    filter_upwards [t,f.eventually (graph_stationary h)] with x hx u
    have e : frameStep v x=E.coord (0,x.2) := (graph_direction_sum E x.2).symm
    have w : b x+E.coord (0,x.2)=centeredOffset E g x := by
      unfold b graphOffset centeredOffset
      rw [←map_add]
      simp
    rw [e,w,show fderiv ℝ (collisionChart ν k) (b x) (E.coord (0,x.2))=0 from u x.2,
      sub_zero] at hx
    exact sub_eq_iff_eq_add.mp hx

end
end SlabHeat3D
