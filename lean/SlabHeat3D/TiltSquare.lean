import SlabHeat3D.TiltDerivative
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped ENNReal NNReal
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup E] [Module ℝ E]

namespace GaussianReadings
variable (G : GaussianReadings μ E)

theorem tilt_square {f : Ω → ℝ} (hf : AllPowers μ f) (v a : E)
    {P : ℝ → ℝ} {p q : ℝ} (j : SecondDirection P p q)
    (e : ∀ t, G.tilt f (v+t • a)=P t*Real.exp (G.pair (v+t • a) (v+t • a)/2)) :
    G.tilt (fun w => G.square a w*f w) v =
      (q+2*G.pair a v*p+G.pair a v^2*P 0)*Real.exp (G.pair v v/2) := by
  have d := G.tilt_second hf v a
  simp_rw [e] at d
  have r := d.unique (j.mul (G.partition_second v a))
  simp only [zero_smul,add_zero] at r
  have b := e 0
  simp only [zero_smul,add_zero] at b
  have id : G.tilt (fun w => G.square a w*f w) v =
      G.tilt (fun w => G.read a w*(G.read a w*f w)) v-G.pair a a*G.tilt f v := by
    unfold tilt
    rw [←integral_const_mul,←integral_sub
      (G.weighted_integrable ((G.powers a).mul ((G.powers a).mul hf)) v)
      ((G.weighted_integrable hf v).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by unfold square; ring
  rw [id,r,b]
  ring

theorem tilt_single (v a : E) :
    G.tilt (G.square a) v=G.pair a v^2*Real.exp (G.pair v v/2) := by
  haveI := (G.law a).isProbabilityMeasure
  have h : AllPowers μ (fun _ => 1) := fun _ _ => memLp_const _
  have k := G.tilt_square h v a (SecondDirection.const 1) (fun t => by rw [G.tilt_one,one_mul])
  simpa using k

def twoMean (x y r : ℝ) := x^2*y^2+4*r*x*y+2*r^2

theorem tilt_two (v a b : E) :
    G.tilt (fun w => G.square b w*G.square a w) v=
      twoMean (G.pair a v) (G.pair b v) (G.pair a b)*Real.exp (G.pair v v/2) := by
  have j := (SecondDirection.affine (G.pair a v) (G.pair a b)).sq
  have k := G.tilt_square (G.square_powers a) v b j (fun t => by rw [G.tilt_single,G.pair_line])
  rw [k,twoMean]
  ring

def threeMean (x y z r s t : ℝ) :=
  x^2*y^2*z^2+4*(r*x*y*z^2+s*x*z*y^2+t*y*z*x^2)+
    2*(r^2*z^2+s^2*y^2+t^2*x^2)+8*(r*s*y*z+r*t*x*z+s*t*x*y)+8*r*s*t

theorem tilt_three (v a b c : E) :
    G.tilt (fun w => G.square c w*(G.square b w*G.square a w)) v=
      threeMean (G.pair a v) (G.pair b v) (G.pair c v) (G.pair a b) (G.pair a c) (G.pair b c)*
        Real.exp (G.pair v v/2) := by
  have x := SecondDirection.affine (G.pair a v) (G.pair a c)
  have y := SecondDirection.affine (G.pair b v) (G.pair b c)
  have j := ((x.sq.mul y.sq).add (((SecondDirection.const (4*G.pair a b)).mul x).mul y)).add
    (SecondDirection.const (2*G.pair a b^2))
  have k := G.tilt_square ((G.square_powers b).mul (G.square_powers a)) v c j
    (fun t => by simp only [G.tilt_two,G.pair_line,twoMean])
  rw [k,threeMean]
  ring

end GaussianReadings


end
end SlabHeat3D
