import SlabHeat3D.FrameQuadraticExpansion
import SlabHeat3D.SignedSquares
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def morseSquare (s y : MorseVariable) := ∑ i,s i*(y i)^2

theorem frame_form_first (Q : Fin 3 → Fin 3 → MorsePoint → ℝ)
    (h : ∀ i j x,Q i j x=Q j i x) (x : MorsePoint) (n : Q 0 0 x≠0) :
    frameForm Q x=
      Q 0 0 x*(x.2 0+Q 0 1 x/Q 0 0 x*x.2 1+Q 0 2 x/Q 0 0 x*x.2 2)^2+
      ((Q 1 1 x-Q 0 1 x^2/Q 0 0 x)*x.2 1^2+
        2*(Q 1 2 x-Q 0 1 x*Q 0 2 x/Q 0 0 x)*x.2 1*x.2 2+
        (Q 2 2 x-Q 0 2 x^2/Q 0 0 x)*x.2 2^2) := by
  simp only [frameForm,Fin.sum_univ_three,h 1 0,h 2 0,h 2 1]
  field_simp
  ring

theorem signed_first_square {a i : ℝ} (s : i^2=1) (p : 0 < i*a) (u : ℝ) :
    a*u^2=i*(Real.sqrt (i*a)*u)^2 := by
  rw [mul_pow,Real.sq_sqrt p.le,←mul_assoc,←mul_assoc,←sq,s,one_mul]

end
end SlabHeat3D
