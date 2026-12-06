import SlabHeat3D.Leg202Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

/-- Extend the next layer's triangle by zero up to the crossing cutoff. -/
def clock203 (R ξ : ℝ) : ℝ → ℂ := (Iic R).indicator (trianglePhase R ξ)

theorem clock_bound203 {R t : ℝ} (hr : 0<R) (ht : 0≤t) (ξ : ℝ) :
    ‖clock203 R ξ t‖≤1 := by
  by_cases h : t≤R
  · rw [clock203,indicator_of_mem (show t ∈ Iic R from h),trianglePhase,norm_mul,
      port_phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr h))]
    exact sub_le_self _ (div_nonneg ht hr.le)
  · simp [clock203,indicator_of_notMem (show t ∉ Iic R from h)]

def cost203 (n : ℕ) (R η t : ℝ) :=
  min 2 (error202 n η t+‖clock203 R (η/n) t-1‖)

theorem cost_bound203 (R η : ℝ) {t : ℝ} (ht : 0≤t) :
    0≤cost203 n R η t ∧ cost203 n R η t≤2 := by
  unfold cost203 error202
  exact ⟨le_min (by norm_num) (by positivity),min_le_left ..⟩

theorem triangle_cont203 (R ξ : ℝ) : Continuous (trianglePhase R ξ) := by
  unfold trianglePhase portPhase
  fun_prop

theorem cost_meas203 (R η : ℝ) : Measurable (cost203 n R η) := by
  have c : Measurable (clock203 R (η/n)) :=
    (triangle_cont203 R _).measurable.indicator measurableSet_Iic
  unfold cost203 error202
  fun_prop

theorem cost_limit203 (B η t : ℝ) (j : ℕ) :
    Tendsto (fun n => cost203 n (growingWindows B n (j+1)) η t) atTop (𝓝 0) := by
  let R := fun n => growingWindows B n (j+1)
  have u : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos _)
  have v : Tendsto (fun n => t/R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u
  have w : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have c : Continuous (fun z : ℝ × ℝ => ((1-z.1:ℝ):ℂ)*portPhase z.2 t) := by
    unfold portPhase
    fun_prop
  have q : Tendsto (fun n => clock203 (R n) (η/n) t) atTop (𝓝 1) := by
    have h := (c.tendsto (0,0)).comp (v.prodMk_nhds w)
    rw [show ((1-(0:ℝ):ℝ):ℂ)*portPhase 0 t=1 by simp [portPhase] ] at h
    apply h.congr'
    filter_upwards [u.eventually (eventually_ge_atTop t)] with n hn
    exact (indicator_of_mem (show t ∈ Iic (R n) from hn) (trianglePhase _ _)).symm
  simpa only [sub_self,norm_zero,add_zero,min_eq_right (by norm_num : (0:ℝ)≤2)] using
    (tendsto_const_nhds (x:=(2:ℝ))).min ((error_limit202 η t).add
      ((q.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm))

end
end SlabHeat3D.EulerSum
