import SlabHeat3D.CenteredCollisionChart
import SlabHeat3D.MorseThreeSquares
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 before (54), in the original nine angular increments. The two maps
are local inverses. Only the three square variables must vanish at a
critical point. No condition is imposed on the remaining phase. -/
structure CollisionMorseChart (ν : ℝ) (k : FreeWaves) where
  toOffset : MorsePoint → WaveOffsets
  fromOffset : WaveOffsets → MorsePoint
  signs : MorseVariable
  residual : MorseParameter → ℝ
  sign_sq : ∀ i,signs i^2=1
  to_zero : toOffset 0=0
  from_zero : fromOffset 0=0
  to_smooth : ContDiffAt ℝ ⊤ toOffset 0
  from_smooth : ContDiffAt ℝ ⊤ fromOffset 0
  residual_smooth : ContDiffAt ℝ ⊤ residual 0
  left : ∀ᶠ x in 𝓝 0,fromOffset (toOffset x)=x
  right : ∀ᶠ u in 𝓝 0,toOffset (fromOffset u)=u
  phase : ∀ᶠ x in 𝓝 0,collisionChart ν k (toOffset x)=morseSquare signs x.2+residual x.1
  critical : ∀ᶠ x in 𝓝 0,fderiv ℝ (collisionChart ν k) (toOffset x)=0 → x.2=0

theorem collision_morse_splitting {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (r : (dispersionHessian ν (collisionWaves k 3)).det≠0)
    (crit : fderiv ℝ (collisionChart ν k) 0=0) :
    Nonempty (CollisionMorseChart ν k) := by
  obtain ⟨E⟩ := collision_frame p k r
  obtain ⟨g,h⟩ := collision_critical_graph p E crit
  obtain ⟨Q,c,a,d,t⟩ := centered_collision_form p h
  obtain ⟨s,F,G,signs,b,f,o,m⟩ := morse_three_squares c a
    (fun i => by rw [d,if_pos rfl]; exact div_ne_zero (E.nonzero i) two_ne_zero)
    (fun i j n => by rw [d,if_neg n])
  have u : Tendsto G (𝓝 0) (𝓝 0) := by
    simpa only [b.inverse_zero] using b.inverse_smooth.continuousAt.tendsto
  have v : Tendsto (uncenterOffset E g) (𝓝 0) (𝓝 0) := by
    simpa only [uncenter_zero h] using (uncenter_smooth h).continuousAt.tendsto
  refine ⟨⟨centeredOffset E g ∘ G,F ∘ uncenterOffset E g,s,
    collisionChart ν k ∘ graphOffset E g,signs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [Function.comp_apply,b.inverse_zero,center_zero h]
  · simp only [Function.comp_apply,uncenter_zero h,b.forward_zero]
  · exact ContDiffAt.comp 0 (by rw [b.inverse_zero]; exact center_smooth h) b.inverse_smooth
  · exact ContDiffAt.comp 0 (by rw [uncenter_zero h]; exact b.forward_smooth) (uncenter_smooth h)
  · exact (collision_chart_smooth p k).contDiffAt.comp 0
      (E.coord.contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk h.smooth))
  · filter_upwards [b.right] with x hx
    simp only [Function.comp_apply,uncenter_center,hx]
  · filter_upwards [v.eventually b.left] with x hx
    simp only [Function.comp_apply,hx,center_uncenter]
  · filter_upwards [u.eventually t,u.eventually m,b.right] with x hx mx rx
    have e : (G x).1=x.1 := (f (G x)).symm.trans (congrArg Prod.fst rx)
    simp only [Function.comp_apply,hx,mx,rx,e]
  · filter_upwards [u.eventually (centered_critical h),b.right] with x hx rx
    intro q
    have e : G x=((G x).1,0) := Prod.ext rfl (hx q)
    have w := congrArg F e
    rw [rx,o] at w
    exact congrArg Prod.snd w

end
end SlabHeat3D
