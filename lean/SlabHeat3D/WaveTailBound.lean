import SlabHeat3D.TwoWaveContinuation
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

def layerCost (Q : ℝ) (r : ℕ) := (1+(r:ℝ))*Q^(2*r+2)
def tailBudget (Q : ℝ) (V : ℕ → ℂ) (s m : ℕ) :=
  ∑ r ∈ range m,layerCost Q (m-r)*‖V (s+r)‖

theorem layer_cost_mono {Q : ℝ} (hQ : 1≤Q) : Monotone (layerCost Q) := by
  have a : 0<Q := zero_lt_one.trans_le hQ
  intro i j h
  unfold layerCost
  exact mul_le_mul (by exact_mod_cast Nat.add_le_add_left h 1)
    (pow_le_pow_right₀ hQ (by omega)) (by positivity) (by positivity)

private def charge (Q : ℝ) (d : ℕ) := (d:ℝ)*Q^(2*d)

private theorem charge_step {Q : ℝ} (hQ : 1≤Q) {q v g e : ℂ} (hq : ‖q‖≤Q) (d : ℕ) :
    let f := q^2*e+q*v*g
    ‖g+f‖+charge Q d*‖f‖≤
      ‖g‖+charge Q (d+1)*‖e‖+layerCost Q (d+1)*‖v‖*‖g‖ := by
  intro f
  have qp : 0<Q := zero_lt_one.trans_le hQ
  have hp : 0≤charge Q d := by unfold charge; positivity
  have a : (1+charge Q d)*Q^2≤charge Q (d+1) := by
    unfold charge
    rw [Nat.cast_add,Nat.cast_one,show 2*(d+1)=2*d+2 by omega,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hQ (n:=2*d)) (sq_nonneg Q)]
  have b : (1+charge Q d)*Q≤layerCost Q (d+1) := by
    calc
      _ ≤ (1+charge Q d)*Q^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := a.trans (by
        unfold charge layerCost
        exact mul_le_mul (by linarith) (pow_le_pow_right₀ hQ (by omega)) (by positivity) (by positivity))
  have h : ‖f‖≤Q^2*‖e‖+Q*‖v‖*‖g‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    gcongr
  calc
    _ ≤ ‖g‖+(1+charge Q d)*‖f‖ := by linarith only [norm_add_le g f]
    _ ≤ ‖g‖+(1+charge Q d)*(Q^2*‖e‖+Q*‖v‖*‖g‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right a (norm_nonneg e),
      mul_le_mul_of_nonneg_right b (mul_nonneg (norm_nonneg v) (norm_nonneg g))]

/-- Charge the first difference only for the distance still to travel.
This stays uniform even for the branch growing away from the interface. -/
theorem wave_tail_bound {Q : ℝ} (hQ : 1≤Q) (V : ℕ → ℂ) {q : ℂ} (hq : ‖q‖≤Q)
    (s m : ℕ) (sm : tailBudget Q V s m≤1/2) : ‖(waveTail V q s m).1‖≤2 := by
  have qp : 0<Q := zero_lt_one.trans_le hQ
  let f := fun r => layerCost Q (m-r)*‖V (s+r)‖
  have partialBound (j : ℕ) (hj : j≤m) : (∑ r ∈ range j,f r)≤1/2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun _ _ _ => by dsimp only [f,layerCost]; positivity)).trans sm
  have est (j : ℕ) (hj : j≤m) :
      ‖(waveTail V q s j).1‖+charge Q (m-j)*‖(waveTail V q s j).2‖≤
      1+2*(∑ r ∈ range j,f r) := by
    induction j with
    | zero => simp [waveTail]
    | succ j ih =>
      have prev := ih (by omega)
      have hp : 0≤charge Q (m-j) := by unfold charge; positivity
      have g : ‖(waveTail V q s j).1‖≤2 := by
        linarith only [prev,partialBound j (by omega),mul_nonneg hp (norm_nonneg (waveTail V q s j).2)]
      have step := charge_step (v:=V (s+j)) (g:=(waveTail V q s j).1) (e:=(waveTail V q s j).2)
        hQ hq (m-(j+1))
      dsimp only at step
      rw [show m-(j+1)+1=m-j by omega] at step
      rw [waveTail,sum_range_succ]
      apply step.trans
      have fp : 0≤f j := by dsimp only [f,layerCost]; positivity
      exact (add_le_add prev (mul_le_mul_of_nonneg_left g fp)).trans_eq (by ring)
  have e := est m le_rfl
  simp only [Nat.sub_self,charge,Nat.cast_zero,zero_mul,add_zero] at e
  linarith only [e,partialBound m le_rfl]

end
end SlabHeat3D
