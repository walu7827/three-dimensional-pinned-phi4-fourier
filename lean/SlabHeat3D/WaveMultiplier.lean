import SlabHeat3D.WaveBasis

/-! # Fourier multipliers on `L²(waveLaw)`

Paper (proof of Proposition pr:gap): the fixed-time cross operators are
convolutions, i.e. Fourier multipliers up to reflection, "The fixed-time
kernel is smooth … give a compact operator." A multiplier with bounded
symbol is bounded; with symbol tending to zero it is compact.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace ENNReal Topology
local notation "H" => Lp ℂ 2 waveLaw
local notation "L2" => lp (fun _ : RelativeStep => ℂ) 2

theorem two_toReal : (2:ℝ≥0∞).toReal=2 := by norm_num

theorem l2_sq (y : L2) : ‖y‖^2=∑' n,‖y n‖^2 := by
  have := lp.norm_rpow_eq_tsum (p:=2) (by rw [two_toReal]; norm_num) y
  rw [two_toReal] at this
  simpa [Real.rpow_two] using this

theorem l2_summable (y : L2) : Summable (fun n => ‖y n‖^2) := by
  have := (memℓp_gen_iff (p:=2) (by rw [two_toReal]; norm_num)).1 y.2
  rw [two_toReal] at this
  simpa [Real.rpow_two] using this

theorem mul_memℓp {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S) (y : L2) :
    Memℓp (fun n => c n*y n) 2 := by
  rw [memℓp_gen_iff (by rw [two_toReal]; norm_num),two_toReal]
  simp_rw [Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((l2_summable y).mul_left (S^2))
  rw [norm_mul,mul_pow]
  gcongr; exact hc n

/-- The multiplier with symbol `c` in the Fourier basis. -/
def waveMult {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => waveBasis.repr.symm ⟨_,mul_memℓp hc (waveBasis.repr f)⟩
      map_add' := fun f g => by
        rw [← map_add]; congr 1; ext n; simp [mul_add]
      map_smul' := fun a f => by
        rw [← map_smul]; congr 1; ext n; simp; ring }
    (max S 0) (fun f => by
      simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearIsometryEquiv.norm_map]
      have e := l2_sq ⟨_,mul_memℓp hc (waveBasis.repr f)⟩
      have e2 := l2_sq (waveBasis.repr f)
      rw [LinearIsometryEquiv.norm_map] at e2
      have le : ‖(⟨_,mul_memℓp hc (waveBasis.repr f)⟩ : L2)‖^2 ≤ (max S 0*‖f‖)^2 := by
        rw [e,mul_pow,e2,← tsum_mul_left]
        refine (l2_summable ⟨_,mul_memℓp hc (waveBasis.repr f)⟩).tsum_le_tsum (fun n => ?_)
          ((l2_summable _).mul_left _)
        change ‖c n*_‖^2 ≤ _
        rw [norm_mul,mul_pow]
        gcongr
        exact (hc n).trans (le_max_left _ _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 le)

theorem waveMult_repr {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S) (f : H) (n : RelativeStep) :
    waveBasis.repr (waveMult hc f) n=c n*waveBasis.repr f n := by
  simp [waveMult]

theorem waveMult_opNorm {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S) :
    ‖waveMult hc‖ ≤ max S 0 :=
  LinearMap.mkContinuous_norm_le _ (le_max_right _ _) _

theorem waveMult_ext {c d : RelativeStep → ℂ} {S T : ℝ} (hc : ∀ n,‖c n‖ ≤ S) (hd : ∀ n,‖d n‖ ≤ T)
    (A : H →L[ℂ] H) (hA : ∀ f n,waveBasis.repr (A f) n=c n*waveBasis.repr f n) : A=waveMult hc := by
  ext1 f
  apply waveBasis.repr.injective
  ext n
  rw [hA,waveMult_repr]

/-- A rank-one piece `f ↦ ⟪e_n,f⟫ e_n` is compact. -/
theorem rank_one_compact (n : RelativeStep) (a : ℂ) :
    IsCompactOperator ((a • innerSL ℂ (stepLp n)).smulRight (stepLp n) : H →L[ℂ] H) := by
  have h1 : IsCompactOperator (a • innerSL ℂ (stepLp n) : H →L[ℂ] ℂ) :=
    (isCompactOperator_id (E:=ℂ)).comp_clm _
  have : ((a • innerSL ℂ (stepLp n)).smulRight (stepLp n) : H →L[ℂ] H)=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (stepLp n)).comp (a • innerSL ℂ (stepLp n)) := by
    ext f; simp [smul_smul]
  rw [this,ContinuousLinearMap.coe_comp']
  exact h1.clm_comp _

/-- **A multiplier whose symbol tends to zero is compact.** -/
theorem waveMult_compact {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S)
    (h0 : Tendsto c cofinite (𝓝 0)) : IsCompactOperator (waveMult hc) := by
  have cl : IsClosed {T : H →L[ℂ] H | IsCompactOperator T} := isClosed_setOf_isCompactOperator
  change waveMult hc ∈ {T : H →L[ℂ] H | IsCompactOperator T}
  rw [← cl.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε εp => ?_
  have fin : {n | ε/2 ≤ ‖c n‖}.Finite := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 h0)
    simp only [sub_zero] at this
    have ev := (this.eventually (gt_mem_nhds (half_pos εp)))
    rw [Filter.eventually_cofinite] at ev
    simpa [not_lt] using ev
  set F := fin.toFinset
  -- the finite part
  let T : H →L[ℂ] H := ∑ n ∈ F,((c n • innerSL ℂ (stepLp n)).smulRight (stepLp n))
  have Tc : IsCompactOperator T := by
    let Sm : Submodule ℂ (H →L[ℂ] H) :=
      { carrier := {T | IsCompactOperator T}
        zero_mem' := isCompactOperator_zero
        add_mem' := fun ha hb => ha.add hb
        smul_mem' := fun c T hT => hT.smul c }
    exact Sm.sum_mem fun n _ => rank_one_compact n (c n)
  have Trepr (f : H) (m : RelativeStep) :
      waveBasis.repr (T f) m=(if m ∈ F then c m else 0)*waveBasis.repr f m := by
    simp only [T,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,innerSL_apply_apply,map_sum,map_smul]
    have e (n : RelativeStep) : stepLp n=waveBasis n := by rw [coe_waveBasis]
    simp_rw [e,waveBasis.repr_self,← waveBasis.repr_apply_apply]
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,lp.single_apply,smul_eq_mul]
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  have bd (n : RelativeStep) : ‖c n-(if n ∈ F then c n else 0)‖ ≤ ε/2 := by
    split_ifs with h
    · simp; positivity
    · have : n ∉ {n | ε/2 ≤ ‖c n‖} := by simpa [F] using h
      simp only [mem_setOf_eq,not_le] at this
      simpa using this.le
  have eq : waveMult hc-T=waveMult bd := by
    refine waveMult_ext (fun n => (bd n)) bd _ fun f n => ?_
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,waveMult_repr,Trepr]
    ring
  refine ⟨T,Tc,?_⟩
  rw [dist_eq_norm,eq]
  calc ‖waveMult bd‖ ≤ max (ε/2) 0 := waveMult_opNorm bd
    _ = ε/2 := max_eq_left (by positivity)
    _ < ε := half_lt_self εp

end
end SlabHeat3D
