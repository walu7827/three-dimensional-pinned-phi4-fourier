import SlabHeat3D.FibreReturn
import SlabHeat3D.FibreTransfer
import SlabHeat3D.SlabReturnTail

/-! # M3, Lemma le:fibre: fixed-time truncation of `D_n` and `D_n^*`

Paper (Lemma le:fibre): "Moreover `D_nu` and `D_n^*u` may be computed, up
to `o(1)` in coefficient norm, by truncating at a fixed time `H`, using
the bare periodic stiffness and frictionless propagation, letting
`n→∞` and then `H→∞`."

The return on the board is `∫_0^n` of the four-leg pairing. Here it is
tested on an arbitrary bounded coefficient `X`; the approximate null
vector `Y` stands in the right slot (`D_n`) or in the left slot
(`D_n^*`).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false

/-- Thresholds from a statement along a joint limit. -/
theorem null_threshold {Ω : Type} {f : Ω → ℕ} {g h : Ω → ℝ} (g0 : ∀ u,0≤g u) (h0 : ∀ u,0≤h u)
    {P : Ω → Prop} (q : ∀ᶠ u in comap f atTop ⊓ comap g (𝓝 0) ⊓ comap h (𝓝 0),P u) :
    ∃ n₀ : ℕ,∃ e>0,∃ τ>0,∀ u,n₀≤f u → g u≤e → h u≤τ → P u := by
  have B := ((atTop_basis (α:=ℕ)).comap f).inf ((Metric.nhds_basis_closedBall (x:=(0:ℝ))).comap g)
    |>.inf ((Metric.nhds_basis_closedBall (x:=(0:ℝ))).comap h)
  obtain ⟨⟨⟨n₀,e⟩,τ⟩,⟨⟨-,e0⟩,τ0⟩,w⟩ := B.eventually_iff.mp q
  refine ⟨n₀,e,e0,τ,τ0,fun u a b c => w ⟨⟨a,?_⟩,?_⟩⟩
  · simpa [abs_of_nonneg (g0 u)] using b
  · simpa [abs_of_nonneg (h0 u)] using c

section band
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem cut_band (r : ℕ) (Y : Matrix J J ℝ) : cutRows phaseDepth205 r Y=band204 r*Y := by
  rw [band_matrix205]
  ext i j
  rw [diagonal_mul]
  simp only [cutRows,of_apply]
  split <;> simp

theorem cut_band_tr (r : ℕ) (Y : Matrix J J ℝ) : cutRows phaseDepth205 r Yᵀ=(Y*band204 r)ᵀ := by
  rw [cut_band,transpose_mul,band_symm]

end band

/-- A board, a time in `[0,R]` and a bounded quadratic coefficient. -/
structure NullSample (ν R b : ℝ) where
  u : Sample205 ν R
  Y : Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ
  size : hsN Y≤b

variable {ν R b : ℝ}

def NullSample.gap (w : NullSample ν R b) : ℝ :=
  hsN (twoLeg (hartreeEnergyRoot w.u.n w.u.M w.u.p zero_le_one w.u.a w.u.s) w.Y)

/-- The limit of an approximate null vector: `n→∞`, `ε→0`, `‖C₂Y‖→0`. -/
def nullLimit (ν R b : ℝ) : Filter (NullSample ν R b) :=
  comap (fun w => w.u.n) atTop ⊓ comap (fun w => w.u.ε) (𝓝 0) ⊓ comap NullSample.gap (𝓝 0)

theorem null_to_sample : Tendsto (fun w : NullSample ν R b => w.u) (nullLimit ν R b)
    (comap (fun u : Sample205 ν R => u.ε) (𝓝 0)) := by
  rw [tendsto_comap_iff]
  exact tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

theorem null_quiet (p : 0<ν) (hb : 0<b) :
    Quiet205 (nullLimit ν R b) (fun w => @phaseDepth205 w.u.n w.u.M) (fun w => w.Y) ∧
    Quiet205 (nullLimit ν R b) (fun w => @phaseDepth205 w.u.n w.u.M) (fun w => w.Yᵀ) := by
  have key (r : ℕ) (δ : ℝ) (hδ : 0<δ) : ∀ᶠ w in nullLimit ν R b,
      hsN (band204 r*w.Y)<δ ∧ hsN (w.Y*band204 r)<δ := by
    obtain ⟨τ,τ0,n₀,h⟩ := band_null_hs (b:=b) p hb r hδ
    have a : ∀ᶠ w in nullLimit ν R b,n₀≤w.u.n :=
      (tendsto_comap.mono_left (inf_le_left.trans inf_le_left)).eventually (eventually_ge_atTop n₀)
    have c : ∀ᶠ w in nullLimit ν R b,w.gap<τ :=
      (tendsto_comap.mono_left inf_le_right).eventually (gt_mem_nhds τ0)
    filter_upwards [a,c] with w a c
    exact h w.u.n w.u.M w.u.a w.u.s w.Y a w.size c.le
  have lim {f : NullSample ν R b → ℝ} (f0 : ∀ w,0≤f w)
      (h : ∀ δ : ℝ,0<δ → ∀ᶠ w in nullLimit ν R b,f w<δ) : Tendsto f (nullLimit ν R b) (𝓝 0) :=
    tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun w => ha.trans_le (f0 w),fun a ha => h a ha⟩
  have hb' : ∃ C : ℝ,0≤C ∧ ∀ᶠ w in nullLimit ν R b,hsN w.Y≤C :=
    ⟨b,hb.le,Eventually.of_forall fun w => w.size⟩
  refine ⟨⟨hb',fun r => ?_⟩,⟨by simpa only [hsN_tr] using hb',fun r => ?_⟩⟩
  · simp only [cut_band]
    exact lim (fun _ => hsN_nonneg _) fun δ hδ => (key r δ hδ).mono fun _ h => h.1
  · simp only [cut_band_tr,hsN_tr]
    exact lim (fun _ => hsN_nonneg _) fun δ hδ => (key r δ hδ).mono fun _ h => h.2

section periodic
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- The return form of the bare periodic frictionless board. -/
def bareForm (ν t : ℝ) (X Y : Matrix J J ℝ) : ℝ :=
  retForm (siteReadingRow (bareRoot ν n M)⁻¹ false) (siteReadingRow (bareRoot ν n M)⁻¹ true)
    (bareRotation ν t)ᵀ X Y

theorem bare_form_cont (p : 0<ν) (X Y : Matrix J J ℝ) : Continuous (fun t => bareForm ν t X Y) := by
  have c : Continuous (fun t => (bareRotation ν t : Matrix J J ℝ)ᵀ) :=
    (rotation_cont205 (n:=n) (M:=M) p).matrix_transpose
  have k (a : Bool) : Continuous (fun _ : ℝ => (siteReadingRow (bareRoot ν n M)⁻¹ a : Matrix (Site n M) J ℝ)) :=
    continuous_const
  have z : Continuous (fun t => posZ (siteReadingRow (bareRoot ν n M)⁻¹ false : Matrix (Site n M) J ℝ)
      (bareRotation ν t)ᵀ) := ((k false).matrix_mul c).matrix_mul continuous_const
  have inn {f g : ℝ → Matrix (Site n M) (Site n M) ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => hsIn (f t) (g t)) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (hf.matrix_elem i j).mul (hg.matrix_elem i j)
  have had {f g : ℝ → Matrix (Site n M) (Site n M) ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => f t ⊙ g t) := continuous_matrix fun i j =>
        (hf.matrix_elem i j).mul (hg.matrix_elem i j)
  unfold bareForm retForm
  exact (continuous_const.mul (inn (had (had z z) z)
    ((((continuous_const.matrix_mul c)).matrix_mul continuous_const).matrix_mul continuous_const))).add
    (continuous_const.mul (inn (had (had z z)
      ((((k false).matrix_mul c).matrix_mul continuous_const).matrix_mul continuous_const))
      ((continuous_const.matrix_mul c).matrix_mul continuous_const)))

end periodic

/-- The four-leg pairing of the board at time `t`. -/
def boardForm {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ) (t : ℝ)
    (X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : ℝ :=
  fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))

/-- **Fixed-time comparison**, uniform for `t∈[0,R]`: board and bare
periodic return agree on an approximate null vector in either slot. -/
theorem return_compare (p : 0<ν) (hb : 0<b) (R : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ n₀ : ℕ,∃ e>0,∃ τ>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      n₀≤n → ε≤e → hsN Y≤b → hsN (twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y)≤τ →
      ∀ t ∈ Icc (0:ℝ) R,∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
        |boardForm (hartreeEnergyRoot n M p zero_le_one a s) t X Y-bareForm ν t X Y|≤δ*hsN X ∧
        |boardForm (hartreeEnergyRoot n M p zero_le_one a s) t Y X-bareForm ν t Y X|≤δ*hsN X := by
  obtain ⟨y,y'⟩ := null_quiet (ν:=ν) (R:=R) (b:=b) p hb
  have t := null_to_sample (ν:=ν) (R:=R) (b:=b)
  have qF := (reading205 (R:=R) p false).pull t
  have qT := (reading205 (R:=R) p true).pull t
  have qE := (flow_approx205 (ν:=ν) (R:=R)).pull t
  have eT (u : Sample205 ν R) : (siteReadingRow (hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s)⁻¹ true :
      Matrix (Site u.n u.M) (SlabCoord (Site u.n u.M)) ℝ)=siteReadingRow (bareRoot ν u.n u.M)⁻¹ true := by
    rw [(rows205 _).2,(rows205 _).2]
  simp only [eT] at qT
  have r1 := ret_out_replace qF qT qE y y'
  have r2 := ret_out_replace qF qT qE.tr y y'
  have small := (r1.eventually_lt_const hδ).and (r2.eventually_lt_const hδ)
  obtain ⟨n₀,e,e0,τ,τ0,h⟩ := null_threshold (fun w => w.u.a) (fun w => hsN_nonneg _) small
  refine ⟨n₀,e,e0,τ,τ0,?_⟩
  intro n M _ ε a s Y hn he hY hC t ht X
  obtain ⟨h1,h2⟩ := h ⟨⟨n,M,inferInstance,ε,p,a,s,t,ht⟩,Y,hY⟩ hn he hC
  dsimp only at h1 h2
  rw [←rotation205 p] at h1 h2
  have eT' := eT ⟨n,M,inferInstance,ε,p,a,s,t,ht⟩
  dsimp only at eT'
  have fin {A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (h : hsN (A-B)<δ) :
      |hsIn X A-hsIn X B|≤δ*hsN X := by
    rw [←hsIn_sub,mul_comm]
    exact (hsIn_le _ _).trans (mul_le_mul_of_nonneg_left h.le (hsN_nonneg _))
  constructor
  · rw [boardForm,return_pair_form,bareForm,ret_form_out,ret_form_out,eT']
    exact fin h1
  · rw [boardForm,return_pair_form,bareForm,ret_form_swap,ret_form_out,
      ret_form_swap _ _ (bareRotation ν t)ᵀ,ret_form_out,eT']
    exact fin h2

/-- **Last claim of Lemma le:fibre.** For every sufficiently large fixed
cutoff `H`, on every large board of bounded aspect ratio, `D_n` and
`D_n^*` on an approximate null vector are given, up to `δ` in
coefficient norm, by the bare periodic return integrated over `[0,H]`. -/
theorem return_truncate (p : 0<ν) (hb : 0<b) {A : ℝ} (hA : 0≤A) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ H : ℝ in atTop,∃ n₀ : ℕ,∃ e>0,∃ τ>0,∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
      ∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      n₀≤n → ε≤e → hsN Y≤b → hsN (twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y)≤τ →
      ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
        |(∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M p zero_le_one a s) t X Y)-
          ∫ t in (0:ℝ)..H,bareForm ν t X Y|≤δ*hsN X ∧
        |(∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M p zero_le_one a s) t Y X)-
          ∫ t in (0:ℝ)..H,bareForm ν t Y X|≤δ*hsN X := by
  obtain ⟨E,C,E0,-,C0,tail⟩ := slab_return_tail p zero_le_one hA
  have lim : Tendsto (fun H : ℝ => C*(2*b)*(1+H)^(-((1:ℝ)/6))) atTop (𝓝 0) := by
    have v := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
    simpa only [Function.comp_def,id_eq,mul_zero] using v.const_mul (C*(2*b))
  filter_upwards [eventually_ge_atTop 0,lim.eventually_lt_const (half_pos hδ)] with H H0 small
  obtain ⟨n₀,e,e0,τ,τ0,cmp⟩ := return_compare p hb H (by positivity : 0<δ/2/(H+1))
  obtain ⟨m,hm⟩ := exists_nat_ge H
  refine ⟨max n₀ m,min e E,lt_min e0 E0,τ,τ0,?_⟩
  intro n M _ asp ε a s Y hn he hY hC X
  set U := hartreeEnergyRoot n M p zero_le_one a s
  have Hn : H≤n := hm.trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  have cB (V W : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
      Continuous (fun t => boardForm U t V W) := by
    have flow : Continuous (fun t => fourthHarmonicFlow U t (energyR2 U⁻¹ W)) :=
      continuous_iff_continuousAt.mpr (fun t => (fourth_harmonic_flow_derivative U _ t).continuousAt)
    unfold boardForm fourthTensorPair; fun_prop
  have nrm (V : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
      quadraticTensorNorm V=Real.sqrt 2*hsN V := by
    unfold quadraticTensorNorm quadraticCoeffSq hsN
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; norm_num [Nat.factorial]
  have key (V W : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
      (vw : hsN V*hsN W≤b*hsN X)
      (c : ∀ t ∈ Icc (0:ℝ) H,|boardForm U t V W-bareForm ν t V W|≤δ/2/(H+1)*hsN X) :
      |(∫ t in (0:ℝ)..n,boardForm U t V W)-∫ t in (0:ℝ)..H,bareForm ν t V W|≤δ*hsN X := by
    have split := intervalIntegral.integral_add_adjacent_intervals
      ((cB V W).intervalIntegrable (μ:=volume) 0 H) ((cB V W).intervalIntegrable (μ:=volume) H n)
    have t1 : |∫ t in H..(n:ℝ),boardForm U t V W|≤δ/2*hsN X := by
      refine (tail n M asp ε a (he.trans (min_le_right _ _)) s V W H n H0 Hn (by simp)).trans ?_
      rw [nrm,nrm]
      have sq : Real.sqrt 2*hsN V*(Real.sqrt 2*hsN W)=2*(hsN V*hsN W) := by
        have := Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
        linear_combination (hsN V*hsN W)*this
      rw [sq]
      have pw : 0≤(1+H)^(-((1:ℝ)/6)) := Real.rpow_nonneg (by linarith) _
      calc C*(2*(hsN V*hsN W))*(1+H)^(-((1:ℝ)/6))
          ≤ C*(2*(b*hsN X))*(1+H)^(-((1:ℝ)/6)) := by gcongr
        _ = C*(2*b)*(1+H)^(-((1:ℝ)/6))*hsN X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right small.le (hsN_nonneg _)
    have t2 : |∫ t in (0:ℝ)..H,(boardForm U t V W-bareForm ν t V W)|≤δ/2*hsN X := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=H)
        (f:=fun t => boardForm U t V W-bareForm ν t V W) (C:=δ/2/(H+1)*hsN X) (fun t ht => by
          rw [uIoc_of_le H0] at ht
          exact c t ⟨ht.1.le,ht.2⟩)
      rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg H0] at this
      refine this.trans ?_
      have : δ/2/(H+1)*H≤δ/2 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
        nlinarith
      calc _ = δ/2/(H+1)*H*hsN X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (hsN_nonneg _)
    rw [intervalIntegral.integral_sub ((cB V W).intervalIntegrable _ _)
      ((bare_form_cont p V W).intervalIntegrable _ _)] at t2
    rw [←split]
    calc _ = |((∫ t in (0:ℝ)..H,boardForm U t V W)-∫ t in (0:ℝ)..H,bareForm ν t V W)+
          ∫ t in H..(n:ℝ),boardForm U t V W| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add t2 t1)
      _ = _ := by ring
  have c := cmp n M a s Y ((le_max_left _ _).trans hn) (he.trans (min_le_left _ _)) hY hC
  exact ⟨key X Y (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hY (hsN_nonneg _))
      fun t ht => (c t ht X).1,
    key Y X (mul_le_mul_of_nonneg_right hY (hsN_nonneg _)) fun t ht => (c t ht X).2⟩

end
end SlabHeat3D.EulerSum
