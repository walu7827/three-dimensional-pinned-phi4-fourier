import SlabHeat3D.Birth215Damping
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "C₀" => (energyDriftMatrix W)ᵀ
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z" => state214 W ε P Q K H g
local notation "E" => Real.exp
local notation "N" => (n:ℝ)

theorem back215 {n : ℕ} (hn : 0<n) {B r t : ℝ} (hr : r ∈ Icc (0:ℝ) B)
    (ht : t ∈ Icc (0:ℝ) ((n:ℝ)*r)) : r-t/n ∈ Icc 0 B := by
  have np : 0<(n:ℝ) := by positivity
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ np).mpr (by rw [mul_comm]; exact ht.2)),
    (sub_le_self _ (div_nonneg ht.1 np.le)).trans hr.2⟩

theorem window215 {n : ℕ} {e B b r : ℝ} (scale : (n:ℝ)*e^2≤b)
    (hr : r ∈ Icc (0:ℝ) B) :
    e^2*((n:ℝ)*r)≤b*B := by
  rw [←mul_assoc,mul_comm (e^2)]
  exact mul_le_mul scale hr.2 hr.1 ((by positivity : 0≤(n:ℝ)*e^2).trans scale)

def stepCost215 (l i : ℕ) (X T : ℝ) :=
  ((2*(l+i)+4:ℕ):ℝ)*(Real.exp X)^(2*(l+(i+1))+4)*T

/-- R24 (216) at an arbitrary level, including the multiplicity of
the true rise, the Jacobian and the full L² gain in the damping. -/
theorem step215 (hn : 0<n) {B b C L D : ℝ} (scale : N*ε^2≤b) (hc : 0≤C)
    (op : ‖F‖≤L)
    (decay : ∀ t ∈ Icc (0:ℝ) (N*B),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (cg : Continuous g) (i : ℕ) (dp : 0≤D) (h : ∀ u ∈ Icc (0:ℝ) B,layerSize (Z i u)≤D)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) B) :
    layerSize (Z (i+1) r)≤stepCost215 l i (b*B*L) (threeCost ν C*Real.sqrt (b*(B+1)))*
      (D*q215 l K (i+1)) := by
  have np : 0<N := by positivity
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have hp := hr.1.trans hr.2
  have cp : 0≤threeCost ν C := Real.sqrt_nonneg _
  have qp := q_pos215 l K (i+1)
  rw [micro_rise214 W ε P Q K H g hn]
  rcases hr.1.eq_or_lt with e|rp
  · rw [←e,mul_zero,intervalIntegral.integral_same,smul_zero]
    have z : layerSize (0 : SlotLevel n M l (i+1))=0 := by simp [layerSize,cLength,cMass]
    rw [z,stepCost215]; positivity
  have rt := mul_pos np rp
  rw [intervalIntegral.integral_of_le rt.le,←integral_Icc_eq_integral_Ioc]
  let w := fun t : ℝ => Real.exp (-damping214 l K (i+1)*t/n)
  let x := fun t : ℝ => Z i (r-t/n)
  have cw : Continuous w := by unfold w; fun_prop
  have cx : Continuous x := (state_cont214 W ε P Q K H cg i).comp (by fun_prop)
  have m := rise_bound215 (k:=2*(l+i)+3) p a s P Q rt hc (mul_nonneg bp hp)
    (window215 scale hr) (fun t ht => decay t ⟨ht.1,ht.2.trans
      (mul_le_mul_of_nonneg_left hr.2 np.le)⟩) cw cx dp (fun t ht => h _ (back215 hn hr ht))
  have sm (y : SlotLevel n M l (i+1)) : layerSize (ε • y)=ε*layerSize y := by
    rw [←Complex.coe_smul,smul_layer_size,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
  rw [sm]
  refine (mul_le_mul_of_nonneg_left m a).trans ?_
  have u := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op (mul_nonneg bp hp))) (2*(l+(i+1))+4)
  have d := damping_bound215 (l:=l) (K:=K) (i:=i+1) hn a scale hr
  have j : ((2*(l+i)+4:ℕ):ℝ)=((2*(l+i)+3:ℕ):ℝ)+1 := by push_cast; ring
  unfold stepCost215
  rw [j]
  have h₀ := mul_le_mul_of_nonneg_left
    (mul_le_mul u d (mul_nonneg a (Real.sqrt_nonneg _)) (by positivity))
    (show 0≤(((2*(l+i)+3:ℕ):ℝ)+1)*threeCost ν C*D by positivity)
  change ε*(_*((E (b*B*‖F‖))^(2*(l+(i+1))+4)*threeCost ν C*Real.sqrt
    (∫ t,w t^2 ∂volume.restrict (Icc (0:ℝ) (N*r)))*D))≤_
  unfold w
  convert h₀ using 1 <;> ac_rfl

end
end SlabHeat3D.EulerSum
