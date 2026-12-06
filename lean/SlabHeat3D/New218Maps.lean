import SlabHeat3D.Pair218Physical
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
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval

open private zero_rows218 from SlabHeat3D.Pair218Mark
open private ordered218 from SlabHeat3D.Old218Piece
open private propagated_size215 from SlabHeat3D.Birth215Start

/-- A curve and its velocity, with the past included for the shift r-t/n. -/
structure Curve218 (B D : ℝ) (x v : ℝ → X) : Prop where
  cv : Continuous v
  dx : ∀ r,HasDerivAt x (v r) r
  bound : ∀ r,r≤B → layerSize (x r)≤D ∧ layerSize (v r)≤D

def tensorMap218 (A : G) (j : ℕ) : ComplexSlots J j →L[ℝ] ComplexSlots J j :=
  LinearMap.toContinuousLinearMap {
    toFun := tensor214 A
    map_add' := by intros; funext z; simp [tensor214,mul_add,sum_add_distrib]
    map_smul' := by intros; funext z; simp [tensor214,Complex.real_smul,mul_sum,mul_left_comm] }

def leg218 (U : Mat) (σ : Pm) (e : LegPair (k+3)) : Y →L[ℝ] Y :=
  ((markMap196 U e).comp (permMap196 σ)).toContinuousLinearMap.restrictScalars ℝ

def born218 (U : Mat) (A : G) (d : ℕ) :
    ComplexSlots J (d+1) →L[ℝ] ComplexSlots J (d+3) :=
  (tensorMap218 A (d+3)).comp (ordered218 U d)

def legCost218 (ν : ℝ) := (1+1/ν)^2*2*readingScale ν^2

theorem leg_bound218 (σ : Pm) (e : LegPair (k+3)) (y : Y) :
    layerSize (leg218 W σ e y)≤legCost218 ν*layerSize y := by
  rw [legCost218,mul_assoc]
  apply mark_size218
  intro c
  have b := pair196 p a s y
  rw [size193,←zero_rows218,same195]
  rw [←pair_time_zero] at b
  exact (timed_read_le _ _ _ _ _).trans b

variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)

theorem leg_move218 (σ : Pm) (e : LegPair (k+3)) {t L D : ℝ} (ht : 0≤t)
    (short : ε^2*t≤1) (lp : 0≤L) (op : ‖F‖≤L) (x : X) (size : layerSize x≤D) :
    layerSize (leg218 W σ e (born218 W (U t) k x-born218 W (propMatrix192 W t) k x))≤
      legCost218 ν*((((k+3:ℕ):ℝ)*(L*(Real.exp L^(k+3)*(Real.sqrt ((1/ν^2)^3)*D))))*(ε^2*t)) := by
  let z := rawRise W⁻¹ (symSlots x)
  let y := tensor214 (propMatrix192 W t) z
  have h : layerSize y≤Real.sqrt ((1/ν^2)^3)*D := by
    have c := propagated_size215 _ z zero_le_one (prop_norm202 p a s ht)
    rw [one_pow,one_mul] at c
    exact c.trans ((start_size218 p a s (symSlots x)).trans
      (mul_le_mul_of_nonneg_left ((sym_layer_size x).trans size) (Real.sqrt_nonneg _)))
  refine (leg_bound218 p a s σ e _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold legCost218; positivity))
  change layerSize (tensor214 (U t) z-y)≤_
  rw [outside_flow215 p a s P Q,tensor_mul215]
  exact extra_move218 _ lp op (mul_nonneg (sq_nonneg _) ht) short y h

/-- Directly retain the integrable two-new-leg decay in the actual
same-degree action, before applying the clock estimate. -/
theorem leg_decay218 (σ : Pm) (e : LegPair (k+3)) (hit : latest196 σ e)
    {t b C Z₀ D L : ℝ} (ht : 0≤t) (bp : 0≤b) (hc : 0<C) (zp : 0≤Z₀)
    (scale : ε^2*t≤b) (op : ‖F‖≤L)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum W W⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (outer : outer215 W (NormedSpace.exp ((ε^2*t) • F)) 0 0 Z₀) (x : X) (size : layerSize x≤D) :
    layerSize (leg218 W σ e (born218 W (U t) k x))≤
      ((1+1/ν)^2*2*(Real.exp (b*L)^(k+1)*(Z₀*(freshCost ν 1 C*D))))*markDecay t := by
  rw [mul_assoc ((1+1/ν)^2*2)]
  apply mark_size218
  intro c
  have fresh : touchesNew ((pairLayout e).trans σ.symm) := ⟨0,hit 0⟩
  have q := fresh_point215 p a s P Q ht le_rfl hc zp scale (by simpa using decay) outer
    _ fresh _ ((sym_layer_size x).trans size) (rows193 n M (0,0,0)) c
  rw [add_zero] at q
  have dp := (layer_size_nonneg _).trans size
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  have mp := mark_decay_pos ht
  refine q.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op bp)) (k+1)) (by positivity)).trans_eq ?_)
  ring

end
end SlabHeat3D.EulerSum
