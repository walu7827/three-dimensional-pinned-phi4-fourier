import SlabHeat3D.Read192TwoBoxes
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
local notation "Rows" => Matrix S J ℝ

def localCost192 (ν : ℝ) (R : ℕ) :=
  Real.sqrt (readingScale ν ^ 2*((readingScale ν ^ 2+1)^2*(readingScale ν*forwardCost ν 1+1)^2*
    ((box192 R).card*((box192 R).card*(2*readingScale ν ^ 2)))))

private theorem count192 {W : Type} [Fintype W] (R : ℕ)
    (g : W → RelativeStep → RelativeStep → Bool → ℝ) {D : ℝ}
    (h : ∀ u v b,(∑ j,g j u v b)≤D) :
    (∑ j,∑ u ∈ box192 R,∑ v ∈ box192 R,∑ b,g j u v b)≤
      (box192 R).card*((box192 R).card*(2*D)) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => (box192 R).card*(2*D)) ?_) (by simp)
  intro u _
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => 2*D) ?_) (by simp)
  intro v _
  rw [sum_comm,Fintype.sum_bool,two_mul]
  exact add_le_add (h _ _ _) (h _ _ _)

variable {e : MarkLayout (d+1+3) (d+1+1)} {r : Fin 2} {f : Fin (d+1+1)} {z : Fin (d+1+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))
    {q : Fin (d+1)} (hq : e (.inl (r.succAbove 0))=q.succ.succ.succ)

include hm hf hz zm zf hq in
theorem local_stack192 (sh : Sh) (X : ComplexSlots J (d+2)) {R : ℕ} {F : Mat} {L : Rows}
    (fr : range192 R F) (lr : near192 id site192 R L)
    (bf : ‖F‖≤readingScale ν ^ 2+1) (bl : ‖L‖≤readingScale ν*forwardCost ν 1+1)
    {H : ℝ} (hp : 0≤H)
    (prev : ∀ (u v : Equiv.Perm S) (b : Bool),
      cLength (read193 ![u,v] U 0 (preceding192 q) ![true,b] X)≤H) :
    cLength (mixedStack192 sh U e r f z X F (oldRow192 U L))≤localCost192 ν R*H := by
  let T := fun i w y => rest192 U e r f z X i y w
  let u := fun h => (sh r).trans (shift192 n M h)
  let v := fun h => (sh (r.succAbove 0)).trans (shift192 n M h)
  let g := fun j h l b => ∑ w,‖physicalSlice192 U (T (u h j) w) b (v l j)‖^2
  have b (h l : RelativeStep) (c : Bool) : (∑ j,g j h l c)≤readingScale ν ^ 2*H^2 := by
    refine (previous_mass192 p a s hm hf hz zm zf hq X (u h) (v l) c).trans ?_
    rw [←c_length_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeff_nonneg _) (prev _ _ _) _) (sq_nonneg _)
  have m := sum_le_sum (s:=univ) fun j _ =>
    two_box192 U T fr lr bf bl (sh r j) (sh (r.succAbove 0) j)
  rw [←mul_sum] at m
  have h := stack_front192 (e:=e) (r:=r) (f:=f) (z:=z) p a s sh X F (oldRow192 U L)
  have sw {I W Y : Type} [Fintype I] [Fintype W] [Fintype Y] (a : I → W → Y → ℝ) :
      (∑ i,∑ w,∑ j,a i w j)=∑ j,∑ i,∑ w,a i w j := by
    simp_rw [sum_comm (s:=univ (α:=W)) (t:=univ (α:=Y))]
    rw [sum_comm]
  rw [sw] at h
  apply (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left
    (m.trans (mul_le_mul_of_nonneg_left (count192 R g b) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    (sq_nonneg _)))).trans_eq
  unfold localCost192
  conv_rhs => rhs; rw [←Real.sqrt_sq hp]
  rw [←Real.sqrt_mul]
  · congr 1
    ring
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (sq_nonneg _)))))

end
end SlabHeat3D.EulerSum
