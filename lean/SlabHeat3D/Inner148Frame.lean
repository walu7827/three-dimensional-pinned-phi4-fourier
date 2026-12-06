import SlabHeat3D.Inner148Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Rows" => S → J → ℂ
local notation "R" => fourLabelRows

theorem innerFrame148_scale {Y : Rows} {d k : ℝ} (g : 0≤d)
    (h : ReturnFrame Y k) (w : S → ℂ) (b : ∀ i,‖w i‖≤d) :
    ReturnFrame (fun i j => w i*Y i j) (d*k) := by
  intro z
  simp_rw [mul_left_comm (z _) (w _),←mul_sum]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h z) g)
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg g (coeff_nonneg _))).mp
  rw [mul_pow,c_length_sq,c_length_sq,cMass,cMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b i) 2) (sq_nonneg _)

theorem innerFrame148_sum {I : Type*} (u : Finset I) (F : I → Rows) (d : ℝ)
    (h : ∀ i ∈ u,ReturnFrame (F i) d) : ReturnFrame (∑ i ∈ u,F i) (u.card*d) := by
  intro z
  simp only [Finset.sum_apply,mul_sum]
  simp_rw [sum_comm (s:=Finset.univ) (t:=u)]
  rw [mul_assoc]
  exact coeff_sum u (fun i l => ∑ j,z j*F i l j) _ (fun i hi => h i hi z)

theorem innerStep148_frame {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d) (ht : 0≤t)
    (v : Fin 4) (j : Fin 3) :
    ReturnFrame (innerStep148 U (diff148 U G H) A t v j)
      (rowCost148 ν d^4*diffCost148 ν*ε^2) := by
  let K := rowCost148 ν d
  have r : 0≤K := by unfold K rowCost148; positivity
  have q := mul_nonneg (diffCost148_nonneg p) (sq_nonneg ε)
  have m := mul_nonneg r (mul_nonneg q r)
  have f := labelFrame148 p a s k h ht
  have b (i : S) : ‖innerDiag148 U (diff148 U G H) A t v j i‖≤K*(diffCost148 ν*ε^2*K) := by
    have w := return_frame_column (framePair148 r q (f (pairedTail v (j.succAbove 0)))
      (f (pairedTail v (j.succAbove 1))) (diff148_frame p a s)) i
    refine le_trans ?_ w
    apply (sq_le_sq₀ (norm_nonneg _) (coeff_nonneg _)).mp
    rw [c_length_sq,cMass]
    let Z := fun l => cPair (diff148 U G H)
      (R U A t l (pairedTail v (j.succAbove 0))) (R U A t i (pairedTail v (j.succAbove 1)))
    exact single_le_sum (f:=fun l => ‖Z l‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have y := innerFrame148_scale m (f (pairedTail v j)) _ b
  have g := return_frame_join r (mul_nonneg m r) (return_frame_flip r (linkFrame148 p a s k h ht v))
    (return_frame_flip (mul_nonneg m r) y)
  exact frameRaise148 g (by unfold K; exact le_of_eq (by ring))

def innerCost148 (ν d : ℝ) := 3*(4*(rowCost148 ν d^4*diffCost148 ν))

include p in
theorem innerCost148_nonneg (d : ℝ) : 0 ≤ innerCost148 ν d := by
  have := diffCost148_nonneg p
  unfold innerCost148
  positivity

theorem innerRows148_frame {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d) (ht : 0≤t) :
    ReturnFrame (innerRows148 U (diff148 U G H) A t) (innerCost148 ν d*ε^2) := by
  unfold innerRows148
  have e : innerCost148 ν d*ε^2=(Fintype.card (Fin 3):ℝ)*
      ((Fintype.card (Fin 4):ℝ)*(rowCost148 ν d^4*diffCost148 ν*ε^2)) := by
    simp only [innerCost148,Fintype.card_fin,Nat.cast_ofNat]
    ring
  rw [e,←card_univ,←card_univ]
  exact innerFrame148_sum _ _ _ fun j _ => innerFrame148_sum _ _ _ fun v _ =>
    innerStep148_frame p a s k h ht v j

end
end SlabHeat3D.EulerSum
