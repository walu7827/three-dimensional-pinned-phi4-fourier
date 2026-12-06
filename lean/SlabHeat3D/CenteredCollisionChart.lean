import SlabHeat3D.CenteredCollisionForm
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {ν : ℝ} {k : FreeWaves} {E : CollisionFrame ν k} {g : MorseParameter → MorseVariable}

def uncenterOffset (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable) (u : WaveOffsets) :=
  ((E.coord.symm u).1,(E.coord.symm u).2-g (E.coord.symm u).1)

theorem uncenter_center (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable)
    (x : MorsePoint) : uncenterOffset E g (centeredOffset E g x)=x := by
  simp [uncenterOffset,centeredOffset]

theorem center_uncenter (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable)
    (u : WaveOffsets) : centeredOffset E g (uncenterOffset E g u)=u := by
  simp [uncenterOffset,centeredOffset]

theorem center_zero (h : CollisionCriticalGraph E g) : centeredOffset E g 0=0 := by
  simp [centeredOffset,h.zero]

theorem uncenter_zero (h : CollisionCriticalGraph E g) : uncenterOffset E g 0=0 := by
  rw [←center_zero h,uncenter_center]

theorem center_smooth (h : CollisionCriticalGraph E g) :
    ContDiffAt ℝ ⊤ (centeredOffset E g) 0 :=
  E.coord.contDiff.contDiffAt.comp 0 (contDiffAt_fst.prodMk
    ((h.smooth.comp 0 contDiffAt_fst).add contDiffAt_snd))

theorem uncenter_smooth (h : CollisionCriticalGraph E g) :
    ContDiffAt ℝ ⊤ (uncenterOffset E g) 0 := by
  have a := E.coord.symm.contDiff.contDiffAt (x:=0) (n:=⊤)
  have b : ContDiffAt ℝ ⊤ g (E.coord.symm 0).1 := by simpa using h.smooth
  exact a.fst.prodMk (a.snd.sub (b.comp 0 a.fst))

theorem centered_critical (h : CollisionCriticalGraph E g) :
    ∀ᶠ x in 𝓝 0,fderiv ℝ (collisionChart ν k) (centeredOffset E g x)=0 → x.2=0 := by
  let J := fun x : MorsePoint => (x.1,g x.1+x.2)
  have c : ContinuousAt J 0 := continuousAt_fst.prodMk
    ((h.smooth.continuousAt.comp (f:=Prod.fst) continuousAt_fst).add continuousAt_snd)
  have t : Tendsto J (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,show J 0=0 by simp [J,h.zero]] using c
  filter_upwards [t.eventually h.unique] with x a
  intro d
  have z : collisionPartial E (J x)=0 := by
    funext i
    change fderiv ℝ (collisionChart ν k) (centeredOffset E g x) _=0
    rw [d]
    rfl
  have u : g x.1+x.2=g x.1 := a z
  exact add_left_cancel (u.trans (add_zero _).symm)

end
end SlabHeat3D
