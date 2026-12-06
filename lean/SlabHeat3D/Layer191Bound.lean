import SlabHeat3D.Layer191Size
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

variable {B C : ℝ}

private theorem duration191 (hb : 0<B) (hn : 0<n) (j : ℕ) :
    0<growingWindows B n j ∧ growingWindows B n j≤(B+1)*n := by
  cases j with
  | zero =>
    rw [growingWindows]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩
  | succ j =>
    rw [growingWindows,mul_comm (n:ℝ)]
    refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
    have h : 0≤windowExponent j := by unfold windowExponent windowRatio; positivity
    exact (Real.exp_le_one_iff.mpr (by linarith : -windowExponent j≤0)).trans (by linarith)

include a s in
/-- Fixed-layer bound for each unsymmetrized V in (191). No estimate
for one choice of differentiated leg is inferred from a signed sum. -/
theorem v191_bound (hn : 0<n) (hb : 0<B) (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 j) :
    layerSize (v191 U B ξ x j t)≤(threeCost ν C*Real.sqrt (B+1))^j*layerSize x := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_rfl
  | succ j ih =>
    let r := growingWindows B n
    let w := paperWeights r (fun _ => 1) ξ
    let u : Path191 j × Fin (layerPred j+1) := t
    obtain ⟨pos,le⟩ := duration191 hb hn j
    have hw := paper_weight_mem (R:=r) ξ (memLp_const (1:ℂ)) j
    have unit : ∀ᵐ v ∂volume.restrict (Icc 0 (r j)),‖w j v‖≤1 := by
      cases j with
      | zero => simp [w,paperWeights,port_phase_unit]
      | succ j => exact paper_weight_unit _ _ (Nat.succ_pos _) pos
    have tw := (time_size_le pos hw unit).trans (Real.sqrt_le_sqrt le)
    rw [Real.sqrt_mul (by linarith : 0≤B+1)] at tw
    have cp : 0≤threeCost ν C := Real.sqrt_nonneg _
    have sn : 0<Real.sqrt n := by positivity
    change layerSize ((Real.sqrt n : ℂ)⁻¹ • layerIntegral U (r j) (w j)
      (rise191 U (v191 U B ξ x j u.1) u.2))≤_
    rw [smul_layer_size,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,
      inv_mul_le_iff₀ sn]
    refine (integrated191_size p a s pos hc
      (fun v hv => decay v ⟨hv.1,hv.2.trans le⟩) hw _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left tw cp) (ih u.1)
      (layer_size_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

end
end SlabHeat3D.EulerSum
