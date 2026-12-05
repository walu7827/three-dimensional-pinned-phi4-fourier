import SlabHeat3D.RecordParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "TG" => Function.HasTemperateGrowth

/-- One derivative used in evaluating the Gaussian Wick contractions of R1 (4). -/
structure WickStep (v : E) (f g : E → ℝ) : Prop where
  growth : TG f
  next : TG g
  value : ∀ x,fderiv ℝ f x v=g x

namespace WickStep
variable {v : E} {f g p q : E → ℝ}

theorem replace (a : WickStep v f g) (e : ∀ x,g x=q x) : WickStep v f q :=
  funext e ▸ a

theorem affine (v : E) (l : E →L[ℝ] ℝ) (c : ℝ) :
    WickStep v (fun x => l x+c) (fun _ => l v) :=
  ⟨l.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _),
    Function.HasTemperateGrowth.const _,fun x => by rw [(l.hasFDerivAt.add_const c).fderiv]⟩

theorem linear (v : E) (l : E →L[ℝ] ℝ) : WickStep v l (fun _ => l v) :=
  ⟨l.hasTemperateGrowth,Function.HasTemperateGrowth.const _,fun _ => by rw [l.fderiv]⟩

theorem constant (v : E) (c : ℝ) : WickStep v (fun _ => c) (fun _ => 0) :=
  ⟨Function.HasTemperateGrowth.const _,Function.HasTemperateGrowth.const _,fun _ => by simp⟩

theorem mul (a : WickStep v f g) (b : WickStep v p q) :
    WickStep v (fun x => f x*p x) (fun x => g x*p x+f x*q x) := by
  refine ⟨a.growth.mul b.growth,(a.next.mul b.growth).add (a.growth.mul b.next),fun x => ?_⟩
  rw [fderiv_fun_mul (a.growth.1.differentiable (by simp) x)
    (b.growth.1.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    a.value,b.value]
  ring

theorem add (a : WickStep v f g) (b : WickStep v p q) :
    WickStep v (fun x => f x+p x) (fun x => g x+q x) := by
  refine ⟨a.growth.add b.growth,a.next.add b.next,fun x => ?_⟩
  rw [fderiv_fun_add (a.growth.1.differentiable (by simp) x)
    (b.growth.1.differentiable (by simp) x)]
  simp [a.value,b.value]

theorem sub (a : WickStep v f g) (b : WickStep v p q) :
    WickStep v (fun x => f x-p x) (fun x => g x-q x) := by
  refine ⟨a.growth.sub b.growth,a.next.sub b.next,fun x => ?_⟩
  rw [fderiv_fun_sub (a.growth.1.differentiable (by simp) x)
    (b.growth.1.differentiable (by simp) x)]
  simp [a.value,b.value]

theorem scale (c : ℝ) (a : WickStep v f g) :
    WickStep v (fun x => c*f x) (fun x => c*g x) :=
  ((constant v c).mul a).replace (fun x => by ring)

theorem sq (a : WickStep v f g) :
    WickStep v (fun x => f x^2) (fun x => 2*f x*g x) := by
  simp only [pow_two]
  exact (a.mul a).replace (fun x => by ring)

theorem cube (a : WickStep v f g) :
    WickStep v (fun x => f x^3) (fun x => 3*f x^2*g x) := by
  have h := (a.sq.mul a).replace (q:=fun x => 3*f x^2*g x) (fun x => by ring)
  simpa only [pow_succ _ 2] using h

end WickStep

end
end SlabHeat3D
