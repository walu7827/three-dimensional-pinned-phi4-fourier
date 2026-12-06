import SlabHeat3D.LocalLayerConstants
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

/-- The bracketed sum of R21 (184). In summand i the paper layer
is i+2, its duration is R (i+1), and qProduct omits the first slot. -/
def macroSumCost (c ε : ℝ) (R : ℕ → ℝ) (a d : ℝ) (k : ℕ) :=
  layerFactor c 1*ε*d+
    (∑ i ∈ range (k-1),layerFactor c (i+2)*
      (d/Real.sqrt (R (i+1))*qProduct ε R (i+1)+
        (a+d/Real.sqrt (R (i+1))+ε*d)*qProduct ε R (i+2)))+
    layerFactor c (k+1)*d*qProduct ε R k

variable {c C ε a d z : ℝ} (R : ℕ → ℝ)

theorem macro_step_cost (hp : 0≤C) (he : 0≤ε)
    (ha : 0≤a) (hd : 0≤d) (hz : 0≤z) (i : ℕ) :
    ε^i*(meanCost c R d z (i+1)+remainderCost c C ε R a d z (i+1))≤
      layerFactor (sourceRate c C) (i+2)*
      (d/Real.sqrt (R (i+1))*qProduct ε R (i+1)+
        (a+d/Real.sqrt (R (i+1))+ε*d)*qProduct ε R (i+2))*z := by
  have p := later_product_nonneg R (i+1)
  have q := later_product_nonneg R (i+2)
  have m : Real.sqrt (2*(Nat.factorial (2*(i+1)+4):ℝ))*layerFactor c (i+2)≤
      layerFactor (sourceRate c C) (i+2) := by
    apply le_trans _ (local_layer_constants hp c (i+2)).2
    apply mul_le_mul_of_nonneg_right _ (layer_factor_pos _ _).le
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast Nat.factorial_le (by omega : 2*(i+1)+4≤2*(i+2)+4)
  have e := (local_layer_constants hp c (i+2)).1
  have r : Real.exp (C*((2:ℝ)*((i+1)+1:ℕ)+3)^4)*layerFactor c (i+2)≤
      layerFactor (sourceRate c C) (i+2) := by
    apply le_trans _ e
    apply mul_le_mul_of_nonneg_right _ (layer_factor_pos _ _).le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hp
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [q_product_identity,q_product_identity ε R (i+1),mul_add,mul_add (layerFactor _ _),
    add_mul]
  apply add_le_add
  · unfold meanCost
    convert mul_le_mul_of_nonneg_right m
      (show 0≤d/Real.sqrt (R (i+1))*(ε^i*laterProduct R (i+1))*z by positivity) using 1 <;> ring
  · unfold remainderCost
    convert mul_le_mul_of_nonneg_right r
      (show 0≤(a+d/Real.sqrt (R (i+1))+ε*d)*(ε^(i+1)*laterProduct R (i+2))*z by positivity)
      using 1 <;> ring

theorem macro_sum_cost (hc : 0≤c) (hp : 0≤C) (he : 0≤ε)
    (ha : 0≤a) (hd : 0≤d) (hz : 0≤z) {k : ℕ} (hk : 0<k) :
    iterationCost c C ε R a d z k≤macroSumCost (sourceRate c C) ε R a d k*z := by
  unfold iterationCost macroSumCost
  rw [add_mul,add_mul,Finset.sum_mul]
  apply add_le_add (add_le_add _ (sum_le_sum fun i _ => macro_step_cost R hp he ha hd hz i))
  · have f := (local_layer_constants hp c k).2.trans
      (layer_factor_mono (show 0≤sourceRate c C by unfold sourceRate; positivity)
        (Nat.le_succ k))
    have eq : qProduct ε R k=ε^(k-1)*laterProduct R k := by
      simpa only [Nat.sub_add_cancel hk] using q_product_identity ε R (k-1)
    rw [eq,lastCost]
    have p := later_product_nonneg R k
    convert mul_le_mul_of_nonneg_right f (show 0≤d*(ε^(k-1)*laterProduct R k)*z by positivity)
      using 1 <;> ring
  · have e := (local_layer_constants hp c 1).1
    norm_num at e
    unfold initialCost
    norm_num
    convert mul_le_mul_of_nonneg_right e (show 0≤ε*d*z by positivity) using 1 <;> ring

end
end SlabHeat3D
