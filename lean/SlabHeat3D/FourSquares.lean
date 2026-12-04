import SlabHeat3D.TiltSquare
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

/-- Edges in order ab, ac, bc, ad, bd, cd. The last three products
are the three unoriented cycles on four labelled vertices. -/
def squareMoment (r s t u v w : ℝ) :=
  4*(r^2*w^2+s^2*v^2+u^2*t^2)+16*(r*s*v*w+r*t*u*w+s*t*u*v)

theorem third_direction (r s t u v w : ℝ) :
    SecondDirection (fun h => threeMean (0+h*u) (0+h*v) (0+h*w) r s t) 0
      (squareMoment r s t u v w) := by
  have x := SecondDirection.affine 0 u
  have y := SecondDirection.affine 0 v
  have z := SecondDirection.affine 0 w
  have a := SecondDirection.const r
  have b := SecondDirection.const s
  have c := SecondDirection.const t
  have k := (((((x.sq.mul y.sq).mul z.sq).add
    ((SecondDirection.const 4).mul (((((a.mul x).mul y).mul z.sq).add
      (((b.mul x).mul z).mul y.sq)).add (((c.mul y).mul z).mul x.sq)))).add
    ((SecondDirection.const 2).mul (((a.sq.mul z.sq).add (b.sq.mul y.sq)).add (c.sq.mul x.sq)))).add
    ((SecondDirection.const 8).mul ((((((a.mul b).mul y).mul z).add
      (((a.mul c).mul x).mul z))).add (((b.mul c).mul x).mul y)))).add (SecondDirection.const (8*r*s*t))
  simp only [zero_mul,mul_zero,zero_add,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at k
  simp only [zero_add,threeMean,squareMoment]
  convert k using 1
  ring

theorem four_integrable (a b c d : E) :
    Integrable (fun w => G.square a w*G.square b w*G.square c w*G.square d w) μ :=
  ((((G.square_powers a).mul (G.square_powers b)).mul (G.square_powers c)).mul
    (G.square_powers d)).integrable

theorem four_squares (a b c d : E) :
    (∫ w, G.square a w*G.square b w*G.square c w*G.square d w ∂μ)=
      squareMoment (G.pair a b) (G.pair a c) (G.pair b c)
        (G.pair a d) (G.pair b d) (G.pair c d) := by
  have j := third_direction (G.pair a b) (G.pair a c) (G.pair b c)
    (G.pair a d) (G.pair b d) (G.pair c d)
  have k := G.tilt_square ((G.square_powers c).mul ((G.square_powers b).mul (G.square_powers a)))
    0 d j (fun t => by
      rw [G.tilt_three,G.pair_line a,G.pair_line b,G.pair_line c]
      simp only [G.pair_zero])
  simp only [tilt,map_zero,Pi.zero_apply,Real.exp_zero,mul_one,G.pair_zero,
    zero_div,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at k
  apply Eq.trans _ k
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

end GaussianReadings


end
end SlabHeat3D
