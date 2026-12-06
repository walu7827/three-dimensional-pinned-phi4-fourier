import SlabHeat3D.MorseSquareIdentity
import SlabHeat3D.MorseTriangular
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Dispersion

/-- Complete the three squares with the six parameters fixed. Since the
center is diagonal, all three pivots stay nonzero on a common neighborhood. -/
theorem morse_three_squares {Q : Fin 3 → Fin 3 → MorsePoint → ℝ}
    (c : ∀ i j,ContDiffAt ℝ ⊤ (Q i j) 0) (h : ∀ i j x,Q i j x=Q j i x)
    (n : ∀ i,Q i i 0≠0) (o : ∀ i j,i≠j → Q i j 0=0) :
    ∃ (s : MorseVariable) (F G : MorsePoint → MorsePoint),
      (∀ i,s i^2=1) ∧ LocalMorsePair F G ∧ (∀ x,(F x).1=x.1) ∧ (∀ z,F (z,0)=(z,0)) ∧
      ∀ᶠ x in 𝓝 0,frameForm Q x=morseSquare s (F x).2 := by
  let A := Q 0 0
  let B := fun x => Q 1 1 x-Q 0 1 x^2/A x
  let C := fun x => Q 1 2 x-Q 0 1 x*Q 0 2 x/A x
  let D := fun x => Q 2 2 x-Q 0 2 x^2/A x
  let H := fun x => D x-C x^2/B x
  have a : ContDiffAt ℝ ⊤ A 0 := c 0 0
  have na : A 0≠0 := n 0
  have nb : B 0≠0 := by simpa [B,o 0 1 (by decide)] using n 1
  have nh : H 0≠0 := by
    simpa [H,C,D,o 0 1 (by decide),o 0 2 (by decide),o 1 2 (by decide)] using n 2
  have b : ContDiffAt ℝ ⊤ B 0 := (c 1 1).sub (((c 0 1).pow 2).div a na)
  have u : ContDiffAt ℝ ⊤ C 0 := (c 1 2).sub (((c 0 1).mul (c 0 2)).div a na)
  have d : ContDiffAt ℝ ⊤ D 0 := (c 2 2).sub (((c 0 2).pow 2).div a na)
  have w : ContDiffAt ℝ ⊤ H 0 := d.sub ((u.pow 2).div b nb)
  obtain ⟨i,si,pi⟩ := square_sign na
  obtain ⟨j,sj,pj⟩ := square_sign nb
  obtain ⟨k,sk,pk⟩ := square_sign nh
  have ai := (contDiffAt_const (c:=i)).mul a
  have bj := (contDiffAt_const (c:=j)).mul b
  have hk := (contDiffAt_const (c:=k)).mul w
  obtain ⟨G,g⟩ := morse_triangle_inverse (ai.sqrt pi.ne') ((c 0 1).div a na)
    ((c 0 2).div a na) (bj.sqrt pj.ne') (u.div b nb) (hk.sqrt pk.ne')
    (Real.sqrt_pos_of_pos pi).ne' (Real.sqrt_pos_of_pos pj).ne' (Real.sqrt_pos_of_pos pk).ne'
  refine ⟨![i,j,k],_,G,?_,g,fun _ => rfl,?_,?_⟩
  · intro l
    fin_cases l
    · exact si
    · exact sj
    · exact sk
  · intro z
    refine Prod.ext rfl ?_
    funext l
    fin_cases l <;> simp [morseTriangle]
  filter_upwards [continuousAt_const.eventually_lt ai.continuousAt pi,
    continuousAt_const.eventually_lt bj.continuousAt pj,
    continuousAt_const.eventually_lt hk.continuousAt pk] with x pa pb ph
  have t := two_squares (a:=B x) (b:=C x) (c:=D x) sj sk pb ph (x.2 1) (x.2 2)
  rw [frame_form_first Q h x (right_ne_zero_of_mul pa.ne'),signed_first_square si pa]
  change _+(B x*x.2 1^2+2*C x*x.2 1*x.2 2+D x*x.2 2^2)=_
  rw [t]
  simp [morseSquare,Fin.sum_univ_three,morseTriangle,H,A]
  ring

end
end SlabHeat3D
