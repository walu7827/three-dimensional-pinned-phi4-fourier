import SlabHeat3D.Marks215Charge
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z₀" => state214 W ε P Q K H g
local notation "N" => (n:ℝ)

/-- All choices of the two labels, components and displaced rows.
The common reading site is part of the square sum. -/
def reads215 (B : Mat) (h : ℝ) (x : X) (D : ℝ) : Prop :=
  ∀ {j : ℕ} (e : MarkLayout k j) (σ : Sh) (c : C₂),Real.sqrt n*size193 σ B h e c x≤D

theorem marks_step215 (hn : 0<n) {B b C Z L₀ X₀ Y₀ : ℝ}
    (scale : N*ε^2≤b) (hc : 0<C) (zp : 0≤Z) (op : ‖F‖≤L₀)
    (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) (B*n),∀ h,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    (cg : Continuous g) (i : ℕ) (xp : 0≤X₀) (yp : 0≤Y₀) (pay : q215 l K (i+1)*Y₀≤X₀)
    (full : ∀ r ∈ Icc (0:ℝ) B,layerSize (Z₀ i r)≤X₀)
    (prev : ∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤h → h≤(B-r)*n →
      reads215 W h (Z₀ i r) (Y₀*delay193 h))
    {r h : ℝ} (hr : r ∈ Icc (0:ℝ) B) (hp : 0≤h) (win : h≤(B-r)*n) :
    reads215 W h (Z₀ (i+1) r)
      (stepCost215 l i (b*B*L₀) (markCost215 ν C B b Z)*X₀*delay193 h) := by
  have np : 0<N := by positivity
  have sn : 0<Real.sqrt n := by positivity
  have dp := delay193_pos hp
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have bh := hr.1.trans hr.2
  have cp := mark_cost_pos215 (ν:=ν) (B:=B) (b:=b) hc zp
  intro j e σ c
  rcases hr.1.eq_or_lt with z|rp
  · rw [←z,state_zero214]
    have eq : size193 σ W h e c 0=0 := by simp [size193,cLength,cMass,read193]
    rw [eq,mul_zero,stepCost215]; positivity
  let R₀ := N*r
  have rt : 0<R₀ := mul_pos np rp
  have wh : R₀+h≤B*n := by unfold R₀; linarith
  let w := fun t : ℝ => Real.exp (-damping214 l K (i+1)*t/n)
  let x := fun t : ℝ => Z₀ i (r-t/n)
  let D := Y₀*delay193 h/Real.sqrt n
  have cw : Continuous w := by unfold w; fun_prop
  have cx : Continuous x := (state_cont214 W ε P Q K H cg i).comp (by fun_prop)
  have q (t : ℝ) (ht : t ∈ Icc (0:ℝ) R₀) {u : ℕ}
      (f : MarkLayout (2*(l+i)+4) u) (τ : Sh) (a₀ : C₂) :
      size193 τ W (t+h) f a₀ (x t)≤D := by
    apply (le_div_iff₀ sn).mpr
    rw [mul_comm]
    exact (prev _ (back215 hn hr ht) _ (add_nonneg ht.1 hp)
      (delay_window215 hn win ht).1 f τ a₀).trans
      (mul_le_mul_of_nonneg_left (delay193_anti hp (le_add_of_nonneg_left ht.1)) yp)
  have m := rise_marks215 (k:=2*(l+i)+3) p a s P Q rt hp hc (mul_nonneg bp bh) zp
    (window215 scale hr) (fun t ht => decay t ⟨ht.1,ht.2.trans wh⟩)
    (fun t ht => outer t ⟨ht.1,(le_add_of_nonneg_right hp).trans (delay_window215 hn win ht).2.2⟩ h)
    cw cx (fun t ht => full _ (back215 hn hr ht)) (H:=fun _ => D)
    (fun _ _ => by unfold D; positivity)
    (((cw.mul continuous_const).pow 2).continuousOn.integrableOn_compact isCompact_Icc) q e σ c
  rw [micro_rise214 W ε P Q K H g hn,intervalIntegral.integral_of_le rt.le,
    ←integral_Icc_eq_integral_Ioc,←Complex.coe_smul,size193_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg a,←mul_assoc]
  refine (mul_le_mul_of_nonneg_left m (mul_nonneg sn.le a)).trans ?_
  let M₀ := Real.exp (b*B*‖F‖)^(2*(l+i)+4)
  have bound := charge215 (ν:=ν) hn a scale hr hp hc zp (show 0≤M₀ by unfold M₀; positivity) xp yp pay
  have le : M₀≤Real.exp (b*B*L₀)^(2*(l+(i+1))+4) := by
    have lp := (norm_nonneg F).trans op
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op (mul_nonneg bp bh))) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) (by omega))
  have deg : ((2*(l+i)+4:ℕ):ℝ)=((2*(l+i)+3:ℕ):ℝ)+1 := by push_cast; ring
  rw [mul_left_comm (Real.sqrt n*ε),stepCost215,deg]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) cp) xp) dp.le

end
end SlabHeat3D.EulerSum
