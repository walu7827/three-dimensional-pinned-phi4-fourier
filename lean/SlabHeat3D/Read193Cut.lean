import SlabHeat3D.Read193Induction
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν ε : ℝ}
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

private theorem cut_integral193 {D : ℝ} (hd : 0≤D)
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1) :
    (∫ t,‖(Ioi D).indicator w t‖*markDecay (t+0) ∂μ)≤13*delay193 D := by
  have eq (t) : ‖(Ioi D).indicator w t‖*markDecay (t+0)=
      (Ioi D).indicator (fun r => ‖w r‖*markDecay r) t := by
    by_cases u : D<t <;> simp [indicator,u]
  simp_rw [eq]
  rw [setIntegral_indicator measurableSet_Ioi,
    show Icc (0:ℝ) R ∩ Ioi D=Ioc D R by ext t; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ioi,Set.mem_Ioc]; grind]
  by_cases z : D≤R
  · have sub : Ioc D R ⊆ Icc (0:ℝ) R := fun t ht => ⟨hd.trans ht.1.le,ht.2⟩
    have le : (∫ t in Ioc D R,‖w t‖*markDecay t)≤∫ t in Ioc D R,markDecay t := by
      apply integral_mono_ae (IntegrableOn.mono_set (mark_integrable hw) sub)
        (((mark_decay_cont R).integrableOn_compact isCompact_Icc).mono_set sub)
      filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) unit,
        ae_restrict_mem measurableSet_Ioc] with t u ht
      exact mul_le_of_le_one_left (mark_decay_pos (sub ht).1).le u
    refine le.trans ?_
    have b := delay193_integral (R:=R-D) (sub_nonneg.mpr z) hd
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (sub_nonneg.mpr z),
      intervalIntegral.integral_comp_add_right markDecay D,zero_add,sub_add_cancel,
      intervalIntegral.integral_of_le z] at b
    exact b
  rw [Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge z)),setIntegral_empty]
  exact mul_nonneg (by norm_num) (delay193_pos hd).le

/-- The t>D part of the last integration in (191), with all earlier
layers and all signs unchanged. -/
def late193 (B : Mat) (b ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ)
    (t : Path191 (j+1)) (D : ℝ) :=
  let r := growingWindows b n
  (Real.sqrt n : ℂ)⁻¹ • layerIntegral B (r j)
    ((Ioi D).indicator (paperWeights r (fun _ => 1) ξ j)) (u191 B b ξ x j t)

variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "H" => hartreeEnergyRoot n M p zero_le_one a s

theorem late193_le (σ : Sh) (hn : 0<n) {b C : ℝ} (hb : 0<b) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((b+1)*n),positionMaximum H H⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 (j+1))
    (e : MarkLayout (layerPred j+3) (layerPred j+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) {D : ℝ} (hd : 0≤D) :
    Real.sqrt n*size193 σ H 0 e c (late193 H b ξ x j t D)≤
      cost193 ν C b (j+1)*layerSize x*delay193 D := by
  let r := growingWindows b n
  let w := paperWeights r (fun _ => 1) ξ j
  let u : Path191 j × Fin (layerPred j+1) := t
  let y := v191 H b ξ x j u.1
  let X := y ∘ slotPerm (Equiv.swap 0 u.2)
  have eq : u191 H b ξ x j t=(-1:ℂ) • rawRise H⁻¹ X := by simp [u191,rise191,X,y,u]
  have sz : layerSize X=layerSize y :=
    congrArg (fun r => Real.sqrt r/Real.sqrt V)
      ((slotPerm (Equiv.swap 0 u.2)).sum_comp (fun i => ‖y i‖^2))
  have wq := window193 hb hn j ξ
  have win : r j+0≤(b+1)*n := by
    have z := elapsed193_le hb n (j+1)
    rw [elapsed193_succ] at z
    unfold r
    linarith [wq.2.1]
  have hw := paper_weight_mem (R:=r) ξ (memLp_const (1:ℂ)) j
  have ht := hw.indicator (measurableSet_Ioi (a:=D))
  have v := fresh193 p zero_le_one a s σ (le_refl 0) win hc decay ht X e hit c
  have sn : 0<Real.sqrt n := by positivity
  unfold late193
  dsimp only
  rw [size193_smul,eq,layer_smul H ht,size193_smul,norm_neg,norm_one,one_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,mul_inv_cancel_left₀ sn.ne']
  rw [sz] at v
  refine v.trans ?_
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  have dp := delay193_pos hd
  have wp := layer_size_nonneg x
  have cp := cost193_nonneg hc ν b j
  have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
  refine (mul_le_mul (cut_integral193 hd hw wq.2.2.2)
    (mul_le_mul_of_nonneg_left (v191_bound p a s hn hb hc.le decay ξ x j u.1) fp.le)
    (mul_nonneg fp.le (layer_size_nonneg y)) (by positivity)).trans ?_
  rw [cost193]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg tp cp)) wp) dp.le)
  exact le_of_eq (by ring)

end
end SlabHeat3D.EulerSum
