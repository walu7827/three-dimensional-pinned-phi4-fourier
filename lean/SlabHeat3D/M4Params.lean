import SlabHeat3D.TwoSlotRecord
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# M4: the coarse factors are `n^{o(1)}`

growing.tex, "Two conventions": "A coarse factor is a quantity at most `exp(Ck^{11}u_*^3)`;
coarse factors are `n^{o(1)}`", with `k=⌊(log n)^{1/11}/log(2+log n)⌋` (eq:cut) and
`u_*=log(2+k)` (technical.tex). `coarse_le`: for fixed `C,c>0`, eventually
`exp(Ck^{11}u_*^3)≤n^c`. Also `k→∞` (`cutDegree_tendsto`).
-/

namespace SlabHeat3D
open Filter Topology

noncomputable section

/-- `u_*=log(2+k)`. -/
def cutU (n : ℕ) : ℝ := Real.log (2+cutDegree n)

theorem cutDegree_le (n : ℕ) (hL : 1 ≤ Real.log n) : (cutDegree n:ℝ) ≤ Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n) :=
  Nat.floor_le (div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith)))

/-- `k^{11}u_*^3≤L/\log(2+L)^8` with `L=\log n≥1`. -/
theorem coarse_exp_le (n : ℕ) (hL : 1 ≤ Real.log n) :
    (cutDegree n:ℝ)^11*cutU n^3 ≤ Real.log n/Real.log (2+Real.log n)^8 := by
  set L := Real.log n
  have hL0 : 0<L := by linarith
  have hl : 1<Real.log (2+L) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_three; linarith
  have hk := cutDegree_le n hL
  have hk0 : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
  have hp : L^((1:ℝ)/11) ≤ L := by
    calc L^((1:ℝ)/11) ≤ L^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L
  have hk1 : (cutDegree n:ℝ) ≤ L := hk.trans ((div_le_self (Real.rpow_nonneg hL0.le _) hl.le).trans hp)
  have hu0 : 0 ≤ cutU n := Real.log_nonneg (by linarith)
  have hu : cutU n ≤ Real.log (2+L) := Real.log_le_log (by linarith) (by linarith)
  have hk11 : (cutDegree n:ℝ)^11 ≤ L/Real.log (2+L)^11 := by
    calc (cutDegree n:ℝ)^11 ≤ (L^((1:ℝ)/11)/Real.log (2+L))^11 := pow_le_pow_left₀ hk0 hk 11
      _ = L/Real.log (2+L)^11 := by
        rw [div_pow,← Real.rpow_natCast (L^((1:ℝ)/11)),← Real.rpow_mul hL0.le]; norm_num
  have hl0 : 0<Real.log (2+L) := by linarith
  calc (cutDegree n:ℝ)^11*cutU n^3 ≤ L/Real.log (2+L)^11*Real.log (2+L)^3 :=
        mul_le_mul hk11 (pow_le_pow_left₀ hu0 hu 3) (by positivity) (by positivity)
    _ = L/Real.log (2+L)^8 := by field_simp

/-- **Coarse factors are `n^{o(1)}`**: for `C,c>0`, eventually `exp(Ck^{11}u_*^3)≤n^c`. -/
theorem coarse_le {C c : ℝ} (hC : 0 ≤ C) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop,Real.exp (C*((cutDegree n:ℝ)^11*cutU n^3)) ≤ (n:ℝ)^c := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h8 : Tendsto (fun n : ℕ => Real.log (2+Real.log n)^8) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ hlog))
  filter_upwards [hlog.eventually (eventually_ge_atTop (1:ℝ)),h8.eventually (eventually_ge_atTop (C/c)),
    eventually_gt_atTop 0] with n hL h8n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hl8 : 0<Real.log (2+Real.log n)^8 := by
    have : 1<Real.log (2+Real.log n) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_three; linarith
    positivity
  rw [Real.rpow_def_of_pos hn',mul_comm (Real.log n)]
  refine Real.exp_le_exp.2 ?_
  have h := coarse_exp_le n hL
  have h2 : C*(Real.log n/Real.log (2+Real.log n)^8) ≤ c*Real.log n := by
    rw [mul_div_assoc',div_le_iff₀ hl8]
    have := (div_le_iff₀ hc).1 h8n
    nlinarith
  calc C*((cutDegree n:ℝ)^11*cutU n^3) ≤ C*(Real.log n/Real.log (2+Real.log n)^8) := mul_le_mul_of_nonneg_left h hC
    _ ≤ c*Real.log n := h2

/-- `k→∞`. -/
theorem cutDegree_tendsto : Tendsto cutDegree atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hγ : (0:ℝ)<1/22 := by norm_num
  -- `L^{1/11}/log(2+L) ≥ L^{1/22}` eventually
  have small : Tendsto (fun L : ℝ => Real.log (2+L)/L^((1:ℝ)/22)) atTop (𝓝 0) := by
    have l1 : Tendsto (fun L : ℝ => Real.log L/L^((1:ℝ)/22)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
    have l2 : Tendsto (fun L : ℝ => Real.log 3/L^((1:ℝ)/22)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_atTop hγ).inv_tendsto_atTop.const_mul (Real.log 3)
      rw [mul_zero] at h
      exact h.congr fun L => by simp [div_eq_mul_inv]
    have l3 := l2.add l1
    rw [add_zero] at l3
    refine squeeze_zero' ?_ ?_ l3
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hL _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      have hp : 0<L^((1:ℝ)/22) := Real.rpow_pos_of_pos (by linarith) _
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hp.le
      rw [←Real.log_mul (x:=3) (y:=L) (by norm_num) (by linarith : (0:ℝ)<L).ne']
      exact Real.log_le_log (by linarith) (by linarith)
  rw [tendsto_atTop]
  intro b
  have hb : Tendsto (fun n : ℕ => Real.log n^((1:ℝ)/22)) atTop atTop := (tendsto_rpow_atTop hγ).comp hlog
  filter_upwards [hlog.eventually ((small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
    (eventually_ge_atTop (1:ℝ))),hb.eventually (eventually_ge_atTop ((b:ℝ)+1))] with n ⟨hs,hL⟩ hbn
  have hL0 : 0<Real.log n := by linarith
  have hl : 0<Real.log (2+Real.log n) := Real.log_pos (by linarith)
  have hp : 0<Real.log n^((1:ℝ)/22) := Real.rpow_pos_of_pos hL0 _
  have hs' : Real.log (2+Real.log n)<Real.log n^((1:ℝ)/22) := by
    rw [div_lt_iff₀ hp] at hs; linarith
  have hx : Real.log n^((1:ℝ)/22) ≤ Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n) := by
    rw [le_div_iff₀ hl]
    have e : Real.log n^((1:ℝ)/11)=Real.log n^((1:ℝ)/22)*Real.log n^((1:ℝ)/22) := by
      rw [← Real.rpow_add hL0]; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_left hs'.le hp.le
  have hk : Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n)-1<(cutDegree n:ℝ) := by
    have := Nat.lt_floor_add_one (Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n)); unfold cutDegree; linarith
  have : (b:ℝ)<cutDegree n+1 := by linarith
  exact_mod_cast (show (b:ℝ) ≤ cutDegree n by
    have := Nat.cast_lt.mp (show ((b:ℕ):ℝ) < ((cutDegree n+1:ℕ):ℝ) by push_cast; linarith)
    exact_mod_cast Nat.lt_succ_iff.mp this)

end

end SlabHeat3D
