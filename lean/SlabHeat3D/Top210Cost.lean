import SlabHeat3D.Top210Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

def rate210 (c : ℝ) := sourceRate (sourceRate c 1) 1

/-- Absorb the degree from the sum over legs and the factorial from
(173) in the same layer factor as in the proof of (184). -/
theorem absorb210 (c : ℝ) (i : ℕ) :
    let k := 2*(i+1)+4
    Real.sqrt (2*(k.factorial:ℝ))*((k:ℝ)*layerFactor c (i+2))≤layerFactor (rate210 c) (i+2) := by
  intro k
  have h : (k:ℝ)≤Real.exp (1*(2*((i+2:ℕ):ℝ)+5)^4) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold k
    push_cast
    linarith [show 2*((i:ℝ)+2)+5≤(2*((i:ℝ)+2)+5)^4 from
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by decide)]
  have u := (local_layer_constants zero_le_one c (i+2)).1
  have v := (local_layer_constants zero_le_one (sourceRate c 1) (i+2)).2
  refine le_trans ?_ v
  apply mul_le_mul _ ((mul_le_mul_of_nonneg_right h (layer_factor_pos _ _).le).trans u)
    (mul_nonneg (Nat.cast_nonneg _) (layer_factor_pos _ _).le) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast Nat.factorial_le (show k≤2*(i+2)+4 by unfold k; omega)

/-- Use the two terms of the summable bound preceding (185). The mark
term is unnecessary for these two contributions. -/
theorem cost210 (B c : ℝ) {n : ℕ} (hn : 0<n) {ε H d z C : ℝ}
    (he : 0≤ε) (hp : 1≤H) (scale : ε*Real.sqrt n≤H)
    (hd : 0≤d) (hz : 0≤z) (hc : 1≤C) (i : ℕ) :
    let R := growingWindows B n
    let k := 2*(i+1)+4
    ε^i*(Real.sqrt B*meanCost c R d z (i+1))+
      ε^(i+2)*(readCost196 B k*((k:ℝ)*(C*(layerFactor c (i+2)*
        (laterProduct R (i+2)*(d*z))))))≤
      Real.sqrt B*C*(3*growingMajorant (rate210 c) H i*(d/Real.sqrt n))*z := by
  intro R k
  let t := Real.sqrt (2*(k.factorial:ℝ))
  let f := layerFactor c (i+2)
  let u := layerFactor (rate210 c) (i+2)
  have cp := zero_le_one.trans hc
  have fp : 0≤f := (layer_factor_pos _ _).le
  have up : 0≤u := (layer_factor_pos _ _).le
  have h : t*((k:ℝ)*f)≤u := absorb210 c i
  have small : t*f≤C*u := by
    refine le_trans ?_ (le_mul_of_one_le_left up hc)
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left fp (show (1:ℝ)≤k by exact_mod_cast (show 1≤k by unfold k; omega)))
      (Real.sqrt_nonneg _)) h
  have q := growing_step_bound B (rate210 c) hn he hp scale (le_refl (0:ℝ)) hd i
  change u*(_+(_+_)*_)≤_ at q
  rw [zero_add,zero_add,q_product_identity ε _ i,q_product_identity ε _ (i+1)] at q
  have p := later_product_nonneg R (i+1)
  have r := later_product_nonneg R (i+2)
  have e : 0≤d/Real.sqrt (R (i+1)) := by positivity
  have b := mul_le_mul_of_nonneg_right small
    (show 0≤Real.sqrt B*(d/Real.sqrt (R (i+1)))*(ε^i*laterProduct R (i+1))*z by positivity)
  have w := mul_le_mul_of_nonneg_right h
    (show 0≤Real.sqrt B*C*(ε*d)*(ε^(i+1)*laterProduct R (i+2))*z by positivity)
  have v := mul_le_mul_of_nonneg_right (show ε*d≤d/Real.sqrt (R (i+1))+ε*d from le_add_of_nonneg_left e)
    (show 0≤Real.sqrt B*C*u*(ε^(i+1)*laterProduct R (i+2))*z by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q (mul_nonneg (Real.sqrt_nonneg _) cp)) hz)
  change ε^i*(Real.sqrt B*(t*(f*laterProduct R (i+1)*d*z/Real.sqrt (R (i+1)))))+
    ε^(i+2)*(Real.sqrt B*t*((k:ℝ)*(C*(f*(laterProduct R (i+2)*(d*z))))))≤
    Real.sqrt B*C*(u*(d/Real.sqrt (R (i+1))*(ε^i*laterProduct R (i+1))+
      (d/Real.sqrt (R (i+1))+ε*d)*(ε^(i+1)*laterProduct R (i+2))))*z
  linear_combination b+w+v

end
end SlabHeat3D.EulerSum
