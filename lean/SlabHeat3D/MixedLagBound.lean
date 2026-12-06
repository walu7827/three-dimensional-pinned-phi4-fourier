import SlabHeat3D.MixedLagDerivative
import SlabHeat3D.MixedLagProjection
import SlabHeat3D.MixedTimeSchur
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
variable {R : ℝ}

theorem mixed_row_bound {α : Type*} [Fintype α] (a b : α → ℝ) (L N : α → α → ℝ)
    {D F : ℝ} (hd : 0≤D) (maxi : ∀ i j,|N i j|≤D)
    (row : ∀ i,(∑ j,L i j ^ 2)≤F) (col : ∀ j,(∑ i,L i j ^ 2)≤F) :
    2*(∑ i,∑ j,(a i*b j)*(L i j ^ 2*N i j))≤D*F*((∑ i,a i^2)+(∑ j,b j^2)) := by
  have step (i j : α) : 2*((a i*b j)*(L i j ^ 2*N i j))≤
      D*(a i^2*L i j^2+b j^2*L i j^2) := by
    have x : 2*|a i*b j|≤a i^2+b j^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a i|-|b j|),sq_abs (a i),sq_abs (b j)]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul x (maxi i j) (abs_nonneg _) (by positivity)) (sq_nonneg (L i j))
    have g := le_abs_self (a i*b j*N i j)
    rw [abs_mul] at g
    linarith only [h,mul_le_mul_of_nonneg_right g (sq_nonneg (L i j))]
  have left : (∑ i,∑ j,a i^2*L i j^2)≤(∑ i,a i^2)*F := by
    simp only [←mul_sum,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have right : (∑ i,∑ j,b j^2*L i j^2)≤(∑ j,b j^2)*F := by
    rw [sum_comm]
    simp only [←mul_sum,sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col j) (sq_nonneg _)
  calc
    _ ≤ ∑ i,∑ j,D*(a i^2*L i j^2+b j^2*L i j^2) := by
      simp only [mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => by simpa only [mul_add] using step i j
    _ ≤ _ := by
      simp only [←mul_sum]
      simp only [sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add left right) hd]

def mixedCost44 (ν C : ℝ) := max (newLegCost ν 1 C) (momentumCost44 ν C)

theorem mixed_cost_pos {C : ℝ} (hc : 0<C) : 0<mixedCost44 ν C :=
  (new_leg_cost_pos zero_le_one hc).trans_le (le_max_left _ _)

theorem mixed_forward_bound {C t : ℝ} (hc : 0<C) (ht : 0≤t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (c d : Bool) (i j : S) :
    |forward44 U t c d i j|≤mixedCost44 ν C*markDecay t := by
  have p := mark_decay_pos ht
  have g (e) := (new_leg_entry_bound hν zero_le_one he hs ht hc.le decay e j i).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (momentumCost44 ν C)) p.le)
  cases d
  · simpa only [forward44,lagRow44,position_site_row,mixedCost44,newLegEntry,initialReading] using g c
  cases c
  · rw [(mixed_derivatives44 hν he hs t i j).2.2.1,abs_neg,
      ←(mixed_derivatives44 hν he hs t i j).2.1]
    simpa only [forward44,lagRow44,position_site_row,mixedCost44,newLegEntry,initialReading] using g true
  · have a : secondDecay t≤markDecay t :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact (momentum_decay44 hν he hs hc.le ht decay i j).trans
      (mul_le_mul (le_max_right _ _) a (by unfold secondDecay; positivity)
        (mixed_cost_pos hc).le)

theorem mixed_position_lag (B : Root) (s t : ℝ) (i j : S) :
    mixedLag B s t (lagRow44 B false i) (lagRow44 B false j)=lagCov B (s-t) i j := by
  rcases le_total s t with h|h
  · rw [mixed_forward B h,lag_forward B h]
    simp only [lagRow44,position_site_row]
  · rw [mixed_swap,lag_swap,mixed_forward B h,lag_forward B h]
    simp only [lagRow44,position_site_row]

theorem mixed_lag_bound {C : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {s t : ℝ} (a : s ∈ Icc (0:ℝ) R) (b : t ∈ Icc (0:ℝ) R)
    (c : Bool) (i j : S) :
    |mixedLag U s t (lagRow44 U c i) (lagRow44 U c j)|≤mixedCost44 ν C*mixedWeight (s,t) := by
  have h (x : ℝ) (l : 0≤x) (u : x≤R) := mixed_forward_bound hν he hs hc l
    (fun y hy => decay y ⟨hy.1,hy.2.trans u⟩) c c
  change _≤_*markDecay |s-t|
  rcases le_total s t with k|k
  · rw [mixed_forward U k,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr k)]
    exact h _ (sub_nonneg.mpr k) (by linarith [a.1,b.2]) i j
  · rw [mixed_swap,mixed_forward U k,abs_of_nonneg (sub_nonneg.mpr k)]
    exact h _ (sub_nonneg.mpr k) (by linarith [b.1,a.2]) j i

end
end SlabHeat3D.EulerSum
