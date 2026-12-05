import SlabHeat3D.CollisionMorseFrame
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {ν : ℝ} {k : FreeWaves}

def collisionPartial (E : CollisionFrame ν k) (x : MorsePoint) : MorseVariable :=
  fun i => fderiv ℝ (collisionChart ν k) (E.coord x) (E.coord (0,morseAxis i))

def collisionStationaryMap (E : CollisionFrame ν k) (x : MorsePoint) : MorsePoint :=
  (x.1,collisionPartial E x)

theorem collision_stationary_smooth (p : 0<ν) (E : CollisionFrame ν k) :
    ContDiff ℝ ⊤ (collisionStationaryMap E) := by
  have c : ContDiff ℝ ⊤ (fderiv ℝ (collisionChart ν k)) :=
    (collision_chart_smooth p k).fderiv_right le_top
  exact contDiff_fst.prodMk (contDiff_pi.mpr (fun _ =>
    (c.comp E.coord.contDiff).clm_apply contDiff_const))

theorem collision_stationary_injective (p : 0<ν) (E : CollisionFrame ν k) :
    Function.Injective (fderiv ℝ (collisionStationaryMap E) 0) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨z,y⟩ h
  let x : MorsePoint := (z,y)
  let γ := fun t : ℝ => t • x
  have a : HasDerivAt γ x 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have b : HasDerivAt (collisionStationaryMap E ∘ γ) 0 0 := by
    have d := ((collision_stationary_smooth p E).differentiable (by simp) (γ 0)).hasFDerivAt
    simpa only [γ,zero_smul,x,h] using d.comp_hasDerivAt 0 a
  let fst := ContinuousLinearMap.fst ℝ MorseParameter MorseVariable
  let snd := ContinuousLinearMap.snd ℝ MorseParameter MorseVariable
  have ba : HasDerivAt (fun s => (γ s).1) z 0 := fst.hasFDerivAt.comp_hasDerivAt 0 a
  have bb : HasDerivAt (fun s => (γ s).1) 0 0 := fst.hasFDerivAt.comp_hasDerivAt 0 b
  have bs : HasDerivAt (fun s => collisionPartial E (γ s)) 0 0 := snd.hasFDerivAt.comp_hasDerivAt 0 b
  have u : z=0 := ba.unique bb
  refine Prod.ext u ?_
  funext i
  have c : ContDiff ℝ ⊤ (fderiv ℝ (collisionChart ν k)) :=
    (collision_chart_smooth p k).fderiv_right le_top
  have d := (c.differentiable (by simp) (E.coord (γ 0))).hasFDerivAt
  have t := (d.comp_hasDerivAt 0
    (E.coord.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 a)).clm_apply
      (hasDerivAt_const 0 (E.coord (0,morseAxis i)))
  have e := t.unique (hasDerivAt_pi.mp bs i)
  change fderiv ℝ (fderiv ℝ (collisionChart ν k)) (E.coord (γ 0))
    (E.coord (z,y)) (E.coord (0,morseAxis i))+_=0 at e
  simp only [γ,zero_smul,map_zero,add_zero,u,E.diagonal] at e
  exact (mul_eq_zero.mp e).resolve_right (E.nonzero i)

end
end SlabHeat3D
