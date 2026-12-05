import SlabHeat3D.WickStep
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- Derivatives of the left Wick cubic times its distinguished row.
The second derivative retains the internal pair, and the third
leaves one of the four rows for the distinguished right row. -/
def wickLeft (c x y : ℝ) := (x^3-3*c*x)*y

def wickFirst (c a b x y : ℝ) :=
  (3*a)*(x^2-c)*y+(x^3-3*c*x)*b

def wickSecond (c a b x y : ℝ) :=
  (6*a^2)*(x*y)+(6*a*b)*(x^2-c)

def wickThird (a b x y : ℝ) := (6*a^3)*y+(18*a^2*b)*x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {X Y R : E → ℝ} {a b d : ℝ}

theorem wick_left_steps (c : ℝ) (x : WickStep v X (fun _ => a))
    (y : WickStep v Y (fun _ => b)) :
    WickStep v (fun s => wickLeft c (X s) (Y s)) (fun s => wickFirst c a b (X s) (Y s)) ∧
    WickStep v (fun s => wickFirst c a b (X s) (Y s)) (fun s => wickSecond c a b (X s) (Y s)) ∧
    WickStep v (fun s => wickSecond c a b (X s) (Y s)) (fun s => wickThird a b (X s) (Y s)) := by
  have h := x.cube.sub (x.scale (3*c))
  have k := x.sq.sub (.constant v c)
  refine ⟨(h.mul y).replace ?_,(((k.scale (3*a)).mul y).add
    (h.mul (.constant v b))).replace ?_,(((x.mul y).scale (6*a^2)).add
      (k.scale (6*a*b))).replace ?_⟩
  all_goals intro s; simp only [wickFirst,wickSecond,wickThird]; ring

theorem wick_product_steps {f g h k : E → ℝ}
    (p : WickStep v f g) (q : WickStep v g h) (r : WickStep v h k)
    (s : WickStep v R (fun _ => d)) :
    WickStep v (fun x => f x*R x) (fun x => g x*R x+d*f x) ∧
    WickStep v (fun x => g x*R x+d*f x) (fun x => h x*R x+(2*d)*g x) ∧
    WickStep v (fun x => h x*R x+(2*d)*g x) (fun x => k x*R x+(3*d)*h x) :=
  ⟨(p.mul s).replace (fun x => by ring),
    ((q.mul s).add (p.scale d)).replace (fun x => by ring),
    ((r.mul s).add (q.scale (2*d))).replace (fun x => by ring)⟩

end
end SlabHeat3D
