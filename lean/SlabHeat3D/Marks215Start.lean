import SlabHeat3D.Marks215Average
import SlabHeat3D.Birth215Growth
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
variable {k d : ℕ}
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

local notation "E" => Real.exp

/-- Retain the actual delayed integral at level zero for R24 (217). -/
theorem input_marks215 (hn : 0<n) {B b Z L₀ D G₀ : ℝ}
    (scale : N*ε^2≤b) (zp : 0≤Z) (dp : 0≤D) (op : ‖F‖≤L₀)
    (outer : ∀ t ∈ Icc (0:ℝ) (B*n),∀ h,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤G₀)
    (seed : ∀ h : ℝ,0≤h → h≤B*n → reads215 W h H (D*delay193 h))
    {r h : ℝ} (hr : r ∈ Icc (0:ℝ) B) (hp : 0≤h) (win : h≤(B-r)*n) :
    reads215 W h (Z₀ 0 r)
      (N⁻¹*((E (b*B*L₀)^(2*l+4)*(Z*(G₀*D)))*(∫ t in Icc (0:ℝ) (N*r),delay193 (t+h)))) := by
  have np : 0<N := by positivity
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have gp := (norm_nonneg _).trans (bound r hr)
  have rp := mul_nonneg np.le hr.1
  have lp := (norm_nonneg _).trans op
  have ep : 1≤E (b*B*L₀) := Real.one_le_exp (mul_nonneg (mul_nonneg bp (hr.1.trans hr.2)) lp)
  let x := fun t : ℝ => g (r-t/n) • H
  have cx : Continuous x := (cg.comp (by fun_prop : Continuous (fun t : ℝ => r-t/n))).smul continuous_const
  intro j e σ c
  have card := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  rw [micro_input214 W ε P Q K H g hn,intervalIntegral.integral_of_le rp,
    ←integral_Icc_eq_integral_Ioc,←Complex.coe_smul,size193_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←integral_const_mul]
  apply read_average215 W hn h σ c e (tensor_cont215 A cx)
    (((delay193_on hp).integrableOn_compact isCompact_Icc).const_mul _)
  intro t ht
  have tp := add_nonneg ht.1 hp
  have dd := (delay193_pos tp).le
  have tw : t ∈ Icc (0:ℝ) (B*n) :=
    ⟨ht.1,(le_add_of_nonneg_right hp).trans (delay_window215 hn win ht).2.2⟩
  have op' := (flow_op215 (n:=n) (M:=M) p a s P Q ht.1
    ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans (window215 scale hr))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op (mul_nonneg bp (hr.1.trans hr.2))))
  have q : reads215 W (t+h) (x t) (G₀*(D*delay193 (t+h))) := reads215.mono
    (reads215.smul (seed _ tp (delay_window215 hn win ht).2.2) (g (r-t/n)))
    (mul_le_mul_of_nonneg_right (bound _ (back215 hn hr ht)) (mul_nonneg dp dd))
  refine (outer215.scaled hn (outer t tw h).2 (mul_nonneg gp (mul_nonneg dp dd)) q e σ c).trans ?_
  rw [mul_assoc, mul_assoc Z, mul_assoc G₀]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) op' j).trans
      (pow_le_pow_right₀ ep (show j≤2*l+4 by omega))) (by positivity)

/-- Uniform level-zero estimate on the remaining delay window in (215). -/
theorem start_marks215 (hn : 0<n) {B b Z L₀ D G₀ : ℝ}
    (scale : N*ε^2≤b) (zp : 0≤Z) (dp : 0≤D) (op : ‖F‖≤L₀)
    (outer : ∀ t ∈ Icc (0:ℝ) (B*n),∀ h,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤G₀)
    (seed : ∀ h : ℝ,0≤h → h≤B*n → reads215 W h H (D*delay193 h))
    {r h : ℝ} (hr : r ∈ Icc (0:ℝ) B) (hp : 0≤h) (win : h≤(B-r)*n) :
    reads215 W h (Z₀ 0 r) (B*(E (b*B*L₀)^(2*l+4)*(Z*(G₀*D)))*delay193 h) := by
  have np : 0<N := by positivity
  have gp := (norm_nonneg _).trans (bound r hr)
  have dp' := delay193_pos hp
  intro j e σ c
  refine (input_marks215 p a s P Q K H hn scale zp dp op outer cg bound seed hr hp win e σ c).trans ?_
  have av : (∫ t in Icc (0:ℝ) (N*r),delay193 (t+h))≤N*r*delay193 h := by
    have q := setIntegral_mono_on ((delay193_on (R:=N*r) hp).integrableOn_compact isCompact_Icc)
      (show Integrable (fun _ => delay193 h) (volume.restrict (Icc (0:ℝ) (N*r))) from integrable_const _) measurableSet_Icc
      (fun t ht => delay193_anti hp (le_add_of_nonneg_left ht.1))
    simpa only [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (mul_nonneg np.le hr.1),
      smul_eq_mul] using q
  rw [inv_mul_le_iff₀ np]
  refine (mul_le_mul_of_nonneg_left (av.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 np.le) dp'.le)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end
end SlabHeat3D.EulerSum
