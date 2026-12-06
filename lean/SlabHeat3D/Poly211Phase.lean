import SlabHeat3D.Invar201Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun ξ => paperWeights R₀ (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)
local notation "X" => fun ξ x j => nextLayerX U R₀ (w₀ ξ) x j
local notation "H" => harmonicAction U

open private duration191 from SlabHeat3D.Layer191Bound

/-- The second allowed last interval in R24 (211). Keep the paper
weights at every earlier level and retain the full normalization. -/
def phaseV211 (A : Matrix I I ℝ) (B ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  ((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerIntegral A (growingWindows B n j) (portPhase ξ)
    (nextLayerX A (growingWindows B n) (paperWeights (growingWindows B n) (fun _ => 1) ξ) x j)

private theorem phase_size211 (hn : 0<n) (hb : 0<B) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    layerSize (phaseV211 U B ξ x j)≤(Fintype.card (Path191 (j+1)):ℝ)*
      ((threeCost ν C*Real.sqrt (B+1))^(j+1)*layerSize x) := by
  obtain ⟨hr,le⟩ := duration191 hb hn j
  have hw : MemLp (portPhase ξ) 2 (volume.restrict (Icc 0 (R₀ j))) := by
    simpa only [one_mul] using weighted_cont_mem (R:=R₀ j) (memLp_const (1:ℂ)) (phase_cont ξ)
  have tw := (time_size_le hr hw (ae_of_all _ (fun t => (port_phase_unit ξ t).le))).trans
    (Real.sqrt_le_sqrt le)
  rw [Real.sqrt_mul (by linarith : 0≤B+1)] at tw
  let K := threeCost ν C*Real.sqrt (B+1)
  have cp : 0≤threeCost ν C := Real.sqrt_nonneg _
  have sn : 0<Real.sqrt n := by positivity
  let Y := fun t => z • layerIntegral U (R₀ j) (portPhase ξ) (u191 U B ξ x j t)
  have eq : phaseV211 U B ξ x j=symSlots (∑ t,Y t) := by
    unfold Y
    rw [←Finset.smul_sum,sym_slots_smul,←layer_sum U hw,←layer_average U hw,
      (normalized191 U B ξ x j).2,layer_smul U hw,smul_smul,←pow_succ']
    rfl
  have bound (t) : layerSize (Y t)≤K^(j+1)*layerSize x := by
    let q : Path191 j × Fin (layerPred j+1) := t
    unfold Y
    rw [smul_layer_size,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,
      inv_mul_le_iff₀ sn]
    refine (integrated191_size p a s hr hc (fun v hv => decay v ⟨hv.1,hv.2.trans le⟩)
      hw (v191 U B ξ x j q.1) q.2).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left tw cp)
      (v191_bound p a s hn hb hc decay ξ x j q.1) (layer_size_nonneg _) (by positivity)).trans_eq ?_
    unfold K
    rw [pow_succ]
    ring
  rw [eq]
  refine (sym_layer_size _).trans ((sum_size198 _).trans ?_)
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _ (fun t _ => bound t)

private theorem phase_parts211 (hn : 0<n) (hb : 0<B) (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    layerSize (H (phaseV211 U B ξ x j))≤
      2*(Real.sqrt n)⁻¹*layerSize (z^j • X ξ x j)+|ξ| *layerSize (phaseV211 U B ξ x j) := by
  let y := layerIntegral U (R₀ j) (portPhase ξ) (X ξ x j)
  let c := (ξ:ℂ)*Complex.I
  have hr := (duration191 hb hn j).1
  have e : layerSize (H y+c • y)≤2*layerSize (X ξ x j) := by
    unfold y c
    rw [first_parts201 U hr.le,two_mul]
    refine (sub201 _ _).trans (add_le_add_left ?_ _)
    rw [smul_layer_size,port_phase_unit,one_mul]
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (propagate_contract p zero_le_one a s hr.le _)) (Real.sqrt_nonneg _)
  let v := z^(j+1) • y
  have h : H v+c • v=z^(j+1) • (H y+c • y) := by
    rw [smul_add,smul_comm _ c]
    exact congrArg (fun u => u+c • v) (harmonic_complex_scale U _ y)
  change layerSize (H v)≤_+|ξ| *layerSize v
  have r := sub201 (H v+c • v) (c • v)
  rw [add_sub_cancel_right,h,smul_layer_size,smul_layer_size,show ‖c‖=|ξ| by simp [c] ] at r
  refine r.trans (add_le_add (le_trans (mul_le_mul_of_nonneg_left e (norm_nonneg _)) ?_) le_rfl)
  rw [smul_layer_size,pow_succ',norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact le_of_eq (by ring)

/-- Both endpoint values in the pure-phase interval give exactly
the same (201) budget as the average and lower endpoint in the triangle. -/
theorem phase_tensor211 (hn : 0<n) (hb : 0<B) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    tensorEstimate201 U η (phaseV211 U B (η/n) x j) (tensorCost201 ν B C j*layerSize x) := by
  let ξ := η/(n:ℝ)
  let K := threeCost ν C*Real.sqrt (B+1)
  let N := (Fintype.card (Path191 (j+1)):ℝ)
  let D := Real.sqrt ((1/ν^2)^3)
  have v := v191_bound p a s hn hb hc decay ξ x
  have y := phase_size211 p a s hn hb hc decay ξ x j
  have u : layerSize (z^j • X ξ x j)≤N*(D*(K^j*layerSize x)) := by
    rw [←(normalized191 U B ξ x j).2]
    refine (sym_layer_size _).trans ((sum_size198 _).trans ?_)
    have h (t : Path191 (j+1)) : layerSize (u191 U B ξ x j t)≤D*(K^j*layerSize x) := by
      let q : Path191 j × Fin (layerPred j+1) := t
      exact (rise191_size p a s (v191 U B ξ x j q.1) q.2).trans
        (mul_le_mul_of_nonneg_left (v j q.1) (Real.sqrt_nonneg _))
    simpa only [card_univ,nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun t _ => h t)
  constructor
  · exact y.trans ((mul_assoc ..).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (layer_size_nonneg _)))
  · refine (phase_parts211 p a s hn hb ξ x j).trans ((add_le_add
      (mul_le_mul_of_nonneg_left u (by positivity))
      (mul_le_mul_of_nonneg_left y (abs_nonneg _))).trans ?_)
    rw [mul_comm 2,mul_assoc]
    simpa only [mul_assoc] using two_rates201 (u:=2*(N*(D*K^j))) (v:=N*K^(j+1))
      (d:=(Real.sqrt n)⁻¹) (by positivity) (abs_nonneg ξ) (layer_size_nonneg x)

end
end SlabHeat3D.EulerSum
