import SlabHeat3D.Four148Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "O" => Offset n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

def rowFour148 (ν D : ℝ) := max 1 (max (longRows44 ν D) (rowCost148 ν D))

theorem decayCost148_nonneg {C : ℝ} (c : 0<C) : 0≤decayCost148 ν C :=
  mul_nonneg (zero_le_one.trans (forward_cost_one zero_le_one)) (new_leg_cost_pos zero_le_one c).le

theorem boardFour148_size {A : Mat} {t C D w : ℝ} (k : 0≤D) (h : PairBound A D)
    (ht : 0≤t) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (b : Kept148) (hb : count148 (rest148 b)=2 ∨ count148 (rest148 b)=3)
    (v : Fin 4) (u : Fin 3 → Bool) (d : Fin 3 → O)
    (hw : ∀ l,‖blockWeight (anchored148 (n:=n) (M:=M) G u) d l‖≤w) :
    size44 (boardFour148 U G A t b v u d)≤
      w*(rowFour148 ν D^5*decayCost148 ν C)*markDecay t := by
  let K := rowFour148 ν D
  let B := decayCost148 ν C*markDecay t
  have one : 1≤K := le_max_left _ _
  have kp := zero_le_one.trans one
  have bp : 0≤B := mul_nonneg (decayCost148_nonneg c) (mark_decay_pos ht).le
  have wp := (norm_nonneg _).trans (hw 0)
  have lr : longRows44 ν D≤K := (le_max_left _ _).trans (le_max_right _ _)
  have kr : rowCost148 ν D≤K := (le_max_right _ _).trans (le_max_right _ _)
  have N (j) := frameRaise148 ((long44_rows p a s k h t ht).1 j) lr
  have F (j) := frameRaise148 (legsFrame148 p a s k h ht v j) kr
  have P := return_frame_flip kp (frameRaise148 (linkFrame148 p a s k h ht v) kr)
  let T := fun j : Fin 3 => tailEdge148 U A t v (takeFour148 b j.succ) (u j) (d j)
  have right (j : Fin 3) (hj : place148 (takeFour148 b j.succ)=false) : ReturnFrame (T j) K := by
    obtain ⟨i,e⟩ := rightFour148 _ hj
    unfold T
    rw [e,rightEdge148 p a s]
    exact shifted148_frame kp (N _) _ _
  obtain ⟨x,y,_,m⟩ := shapeFour148 b hb
  have small : (∀ l i,‖T 1 l i‖≤B) ∨ (∀ l i,‖T 2 l i‖≤B) := by
    obtain ⟨j,e⟩ := rightFour148 _ x
    obtain ⟨o,f⟩ := rightFour148 _ y
    have ne : pairedTail v j≠pairedTail v o := fun g =>
      (takeFour148 b).injective.ne (by decide : (2 : Fin 4)≠3)
        (e.trans ((congrArg last148 ((pairedTail v).injective g)).trans f.symm))
    have bound (r : Fin 3) (g : pairedTail v r≠3) (z d l i) :
        ‖tailEdge148 U A t v (last148 r) z d l i‖≤B := by
      rw [rightEdge148 p a s]
      exact shifted148_le _ _ _ _ bp (decayFour148 p a s A ht c decay _ g i)
    by_cases g : pairedTail v j=3
    · right
      change ∀ l i,‖tailEdge148 U A t v (takeFour148 b 3) _ _ l i‖≤B
      rw [f]
      exact bound o (fun z => ne (g.trans z.symm)) _ _
    · left
      change ∀ l i,‖tailEdge148 U A t v (takeFour148 b 2) _ _ l i‖≤B
      rw [e]
      exact bound j g _ _
  refine le_trans (b:=K*(K*(w*(K*(B*(K*K)))))) ?_ (by unfold B K; exact le_of_eq (by ring))
  unfold boardFour148
  dsimp only
  rcases m with ⟨g,f⟩|⟨g,f⟩
  · rw [f]
    exact twoFour148_size one wp (by positivity) hw (leftEdge148 p a s A t v _ g _ _)
      (tripleFour148 kp bp (right 1 x) (right 2 y) P small) (F _) (F _)
  · rw [f]
    exact threeFour148_size kp wp (by positivity) hw P
      (tripleFour148 kp bp (right 1 x) (right 2 y) (right 0 g) small) (F _) (F _)

end
end SlabHeat3D.EulerSum
