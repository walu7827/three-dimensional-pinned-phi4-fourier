import SlabHeat3D.Triple218Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff
variable {l : ℕ} (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)

def newCost218 (ν b L C Z D : ℝ) (k : ℕ) :=
  ‖(k:ℂ)+1‖*(readingScale ν^2*(Real.exp (b*L)^(k+1)*(Z*(freshCost ν 1 C*D))))

theorem newCost_nonneg218 {ν b L C Z D : ℝ} (hc : 0<C) (zp : 0≤Z) (dp : 0≤D) (k : ℕ) :
    0≤newCost218 ν b L C Z D k := by
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  unfold newCost218
  positivity

/-- Read two of the three new positions first, so that the tail keeps
the integrable decay d(t) from (215) even with the full propagation. -/
theorem new_decay218 {t b C Z D L : ℝ} (ht : 0≤t) (bp : 0≤b) (hc : 0<C) (zp : 0≤Z)
    (scale : ε^2*t≤b) (op : ‖F‖≤L)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum W W⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (outer : outer215 W (O t) 0 0 Z) (x : X) (size : layerSize x≤D) :
    layerSize (newAction218 W (U t) x)≤newCost218 ν b L C Z D k*markDecay t := by
  let σ := Equiv.refl (Fin (k+3))
  let y := tensor214 (U t) (rawRise W⁻¹ (symSlots x))
  have hit : touchesNew (pair197 σ) := ⟨0,show 0<3 by decide⟩
  have q := fresh_point215 p a s P Q ht le_rfl hc zp scale (by simpa using decay) outer
    (pair197 σ) hit _ ((sym_layer_size x).trans size) (rows193 n M (0,0,0)) (fun _ => false)
  rw [add_zero] at q
  have dp := (layer_size_nonneg _).trans size
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  have mp := mark_decay_pos ht
  have v := q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op bp)) (k+1)) (by positivity))
  change layerSize (((k:ℂ)+1) • symSlots (send197 W true (triple197 W σ y)))≤_
  rw [smul_layer_size]
  refine (mul_le_mul_of_nonneg_left ((sym_layer_size _).trans
    ((third_bound197 p a s true σ y).trans (mul_le_mul_of_nonneg_left v (sq_nonneg _))))
    (norm_nonneg _)).trans_eq ?_
  unfold newCost218
  ring

theorem new_cont218 (B : Mat) (D : G) {x : ℝ → X} (cx : Continuous x) :
    Continuous (fun t => newAction218 B (NormedSpace.exp (t • D)) (x t)) :=
  (newReturn218 B k).continuous.comp (tensor_cont215 D
    (raw_cont215 B⁻¹ (symMap215.continuous.comp cx)))

theorem new_zero218 (B : Mat) (D : G) : newAction218 B D (0 : X)=0 := by
  have z : rawRise B⁻¹ (symSlots (0 : X))=0 := by
    rw [show symSlots (0 : X)=0 from symMap215.map_zero]
    funext v
    simp [rawRise,Finset.sum_apply,attachThree,attachLeg,complexMomentumSlice]
  have h : tensor214 D (0 : Y)=0 := by funext v; simp [tensor214]
  rw [newAction218,z,h,map_zero]

end
end SlabHeat3D.EulerSum
