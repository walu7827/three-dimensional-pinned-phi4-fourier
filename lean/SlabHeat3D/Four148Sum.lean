import SlabHeat3D.Four148Estimate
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
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

def fourCost148 (ν C D : ℝ) (r : ℕ) :=
  ∑ _ ∈ incidence148 r,∑ _ : Fin 4,∑ _ : Fin 3 → Bool,
    weightCost148 ν*(rowFour148 ν D^5*decayCost148 ν C)

include p in
theorem fourCost148_nonneg {C : ℝ} (c : 0<C) (D : ℝ) (r : ℕ) : 0≤fourCost148 ν C D r := by
  have w : 0≤weightCost148 ν := mul_nonneg
    (rank_prefactor_nonneg p zero_le_one (le_trans (by norm_num : (0:ℝ)≤4) (le_max_left _ _)) _)
    (pow_nonneg (tail_cost_nonneg p zero_le_one (by decide : 0<5)) _)
  have k : 0≤rowFour148 ν D := zero_le_one.trans (le_max_left _ _)
  have z := decayCost148_nonneg (ν:=ν) c
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem pointFour148_size {A : Mat} {t C D : ℝ} (k : 0≤D) (h : PairBound A D)
    (ht : 0≤t) (c : 0<C)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {r : ℕ} (hr : r=2 ∨ r=3) :
    layerSize (collect148 (labelledSixth U A t) (connected148 U G r) 2)≤
      (ε*fourCost148 ν C D r)*markDecay t := by
  rw [layerMatrix148]
  have e := boardFour148_sum p a s A t hr
  change size44 (Matrix.of fun i j => collect148 (labelledSixth U A t) (connected148 U G r) 2 ![i,j])≤_
  rw [e,fourCost148]
  simp only [mul_sum,sum_mul]
  refine (sizeSum148 _ _).trans (sum_le_sum fun b hb =>
    (sizeSum148 _ _).trans (sum_le_sum fun v _ =>
      (sizeSum148 _ _).trans (sum_le_sum fun u _ => ?_)))
  obtain ⟨w,hw,bw⟩ := anchored148_bound (n:=n) (M:=M) p a s u
  have z : count148 (rest148 b)=2 ∨ count148 (rest148 b)=3 := (mem_filter.mp hb).2.symm ▸ hr
  have kp : 0≤rowFour148 ν D := zero_le_one.trans (le_max_left _ _)
  have dp := decayCost148_nonneg (ν:=ν) c
  refine (sizeSum148 _ _).trans ((sum_le_sum fun d _ =>
    boardFour148_size p a s k h ht c decay b z v u d (hw d)).trans ?_)
  rw [←sum_mul,←sum_mul,←mul_assoc ε]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bw (by positivity)) (mark_decay_pos ht).le

theorem four148_integral (V : Root) (μ : Measure Ph) (A : Mat) (r : ℕ) (L T ξ : ℝ)
    (y : Fin 2 → J) :
    collect148 (raw148 V A L T ξ) (connected148 V μ r) 2 y=
      ∫ t in Icc L T,portPhase ξ t*collect148 (labelledSixth V A t) (connected148 V μ r) 2 y := by
  let g := fun u : Fin 6 → J => ∑ b : Kept148,if u ∘ retain148 b=y then
    (connected148 V μ r u (rest148 b):ℂ) else 0
  have e (X : ComplexSlots J 6) :
      collect148 X (connected148 V μ r) 2 y=∑ u,g u*X u := by
    simp only [collect148,g,rest148,sum_mul,ite_mul,zero_mul]
    exact sum_comm
  simp_rw [e]
  exact test148_raw V A L T ξ g

theorem four148_cont (V : Root) (μ : Measure Ph) (A : Mat) (r : ℕ) (y : Fin 2 → J) :
    Continuous (fun t => collect148 (labelledSixth V A t) (connected148 V μ r) 2 y) := by
  refine continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun u _ => ?_
  by_cases h : u ∘ retain148 b=y
  · simp only [h,if_true]
    exact continuous_const.mul (labelled148_cont V A u)
  · simp only [h,if_false]
    exact continuous_const

end
end SlabHeat3D.EulerSum
