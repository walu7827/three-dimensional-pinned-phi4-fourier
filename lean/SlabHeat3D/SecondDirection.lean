import SlabHeat3D.OrderedDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- A twice differentiated scalar function, storing the derivatives at
zero and a differentiable witness for its first derivative. -/
def SecondDirection (f : ℝ → ℝ) (p q : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ g 0=p ∧ HasDerivAt g q 0

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem SecondDirection.unique (h : SecondDirection f a b) (k : SecondDirection f c d) : b=d := by
  obtain ⟨u,i,_,p⟩ := h
  obtain ⟨v,j,_,q⟩ := k
  have e : u=v := funext fun t => (i t).unique (j t)
  subst v
  exact p.unique q

theorem SecondDirection.const (x : ℝ) : SecondDirection (fun _ => x) 0 0 :=
  ⟨fun _ => 0,fun t => hasDerivAt_const t x,rfl,hasDerivAt_const _ _⟩

theorem SecondDirection.affine (x y : ℝ) : SecondDirection (fun t => x+t*y) y 0 :=
  ⟨fun _ => y,fun t => by simpa using ((hasDerivAt_id' t).mul_const y).const_add x,
    rfl,hasDerivAt_const _ _⟩

theorem SecondDirection.add (h : SecondDirection f a b) (k : SecondDirection g c d) :
    SecondDirection (fun t => f t+g t) (a+c) (b+d) := by
  obtain ⟨u,i,r,p⟩ := h
  obtain ⟨v,j,s,q⟩ := k
  exact ⟨fun t => u t+v t,fun t => (i t).add (j t),congrArg₂ (·+·) r s,p.add q⟩

theorem SecondDirection.mul (h : SecondDirection f a b) (k : SecondDirection g c d) :
    SecondDirection (fun t => f t*g t) (a*g 0+f 0*c) (b*g 0+2*a*c+f 0*d) := by
  obtain ⟨u,i,rfl,p⟩ := h
  obtain ⟨v,j,rfl,q⟩ := k
  refine ⟨fun t => u t*g t+f t*v t,fun t => (i t).mul (j t),rfl,?_⟩
  exact ((p.mul (j 0)).add ((i 0).mul q)).congr_deriv (by ring)

theorem SecondDirection.sq (h : SecondDirection f a b) :
    SecondDirection (fun t => f t^2) (2*f 0*a) (2*(a^2+f 0*b)) := by
  simp only [pow_two]
  convert h.mul h using 1 <;> ring

theorem SecondDirection.exp (h : SecondDirection f a b) :
    SecondDirection (fun t => Real.exp (f t)) (Real.exp (f 0)*a) (Real.exp (f 0)*(a^2+b)) := by
  obtain ⟨u,i,rfl,p⟩ := h
  exact ⟨fun t => Real.exp (f t)*u t,fun t => (i t).exp,rfl,
    ((i 0).exp.mul p).congr_deriv (by ring)⟩


end
end SlabHeat3D
