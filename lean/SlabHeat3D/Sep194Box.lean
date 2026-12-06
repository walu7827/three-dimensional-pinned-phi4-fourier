import SlabHeat3D.Sep194Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "R" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
local notation "Sh" => Equiv.Perm I

private theorem second194 (H : Mat) (e : MarkLayout k d) (K : X)
    (u v : Sh) (b : Bool) (B : R) (z : (Fin d → J) × I) :
    physicalSlice192 H (fun x => ∑ y,(B (v z.2) y:ℂ)*K (putMarks e ![x,y] z.1)) b (u z.2)=
      ∑ y,(B (v z.2) y:ℂ)*physicalSlice192 H
        (fun x => K (putMarks e ![x,y] z.1)) b (u z.2) := by
  simp only [physicalSlice192,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem sum_box194 {Z : Type} [Fintype Z] {r : ℕ} {f : Z → ℂ}
    {g : RelativeStep → Bool → Z → ℂ} {c b : ℝ}
    (h : ∀ z,‖f z‖^2≤c^2*(∑ t ∈ box192 r,∑ i,‖g t i z‖^2))
    (a₀ : ∀ t i,cMass (g t i)≤b) :
    cMass f≤c^2*(((box192 r).card:ℝ)*(2*b)) := by
  refine (sum_le_sum (fun z _ => h z)).trans ?_
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro t _
  rw [sum_comm,Fintype.sum_bool,two_mul]
  exact add_le_add (a₀ t true) (a₀ t false)

/-- Apply the two finite neighbourhood bounds before summing over
the free indices. Coincident translates only enlarge the square sum. -/
theorem box194 (H : Mat) (e : MarkLayout k d) (K : X) {A B : R} {r t : ℕ}
    (la : near192 id site192 r A) (lb : near192 id site192 t B)
    {c f b : ℝ} (ha : ‖A‖≤c) (hb : ‖B‖≤f) (bp : 0≤b)
    (h : ∀ (u v : Sh) (i j : Bool),cLength (read193 ![u,v] H 0 e ![i,j] K)≤b)
    (u v : Sh) :
    cLength (test194 e (oldRow192 H A) (oldRow192 H B) u v K)≤
      Real.sqrt (c^2*((box192 r).card* (2*(f^2*((box192 t).card*2)))))*b := by
  let L := fun t => u.trans (shift192 n M t)
  let D := fun t => v.trans (shift192 n M t)
  let g := fun w i z => test194 e (rowMatrix192 H 0 i) (oldRow192 H B) (L w) v K z
  apply (sq_le_sq₀ (coeff_nonneg _) (by positivity)).mp
  rw [c_length_sq,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [mul_assoc]
  apply sum_box194 (r:=r) (g:=g)
  · intro z
    exact old_box192 H _ la ha (u z.2)
  intro w i
  apply sum_box194 (r:=t) (g:=fun y j => read193 ![L w,D y] H 0 e ![i,j] K)
  · intro z
    simp only [←physical194]
    change ‖physicalSlice192 H (fun x => ∑ y,(oldRow192 H B (v z.2) y:ℂ)*
      K (putMarks e ![x,y] z.1)) i (L w z.2)‖^2≤_
    rw [second194 H e K (L w) v]
    refine (old_box192 H _ lb hb (v z.2)).trans_eq ?_
    congr 1
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro j _
    exact congrArg (fun x : ℂ => ‖x‖^2)
      (second194 H e K (L w) (D y) i (rowMatrix192 H 0 j) z).symm
  intro y j
  rw [←c_length_sq]
  exact pow_le_pow_left₀ (coeff_nonneg _) (h _ _ _ _) 2

end
end SlabHeat3D.EulerSum
