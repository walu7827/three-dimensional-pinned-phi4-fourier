import SlabHeat3D.M4Recursion
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M4: the time-square estimate of a rise in the recursion (le:gr-coarse)

growing.tex, proof of le:gr-coarse: "the time-square estimate of
Lemma~\ref{le:threeleg}(ii) for the three new legs acts on the same duration".
A rise enters `Z_{i+1}` through the Duhamel term `∫_0^re^{(r-u)A}𝖱g(u)du`.
By duality it is read by `𝖱^*e^{tA^*}`, the three-leg reading of the
propagated test; a time-square bound
`∫_0^r‖𝖱^*e^{tA}^*x‖²dt≤K‖x‖²` gives `‖∫_0^re^{(r-u)A}𝖱g‖²≤K∫_0^r‖g‖²`
(`duh_rise_sq`).
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set
open scoped InnerProductSpace

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exp_mul_neg (A : V →L[ℝ] V) (r u : ℝ) :
    NormedSpace.exp (r • A)*NormedSpace.exp ((-u) • A)=NormedSpace.exp ((r-u) • A) := by
  have c1 : Commute (r • A) ((-u) • A) := ((Commute.refl A).smul_left r).smul_right (-u)
  have rad := NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1 (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))
    (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)),← add_smul,sub_eq_add_neg]

/-- `duh A f r=∫_0^re^{(r-u)A}f(u)du`. -/
theorem duh_eq (A : V →L[ℝ] V) {f : ℝ → V} (hf : Continuous f) (r : ℝ) :
    duh A f r=∫ u in (0)..r,NormedSpace.exp ((r-u) • A) (f u) := by
  have cg : Continuous fun u : ℝ => NormedSpace.exp ((-u) • A) (f u) :=
    ((exp_cont A).comp continuous_neg).clm_apply hf
  simp only [duh]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cg.intervalIntegrable 0 r)]
  refine integral_congr fun u _ => ?_
  simp only [← ContinuousLinearMap.mul_apply,exp_mul_neg]

theorem duh_add (A : V →L[ℝ] V) {f g : ℝ → V} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    duh A (fun u => f u+g u) r=duh A f r+duh A g r := by
  have cf : Continuous fun u : ℝ => NormedSpace.exp ((-u) • A) (f u) :=
    ((exp_cont A).comp continuous_neg).clm_apply hf
  have cg : Continuous fun u : ℝ => NormedSpace.exp ((-u) • A) (g u) :=
    ((exp_cont A).comp continuous_neg).clm_apply hg
  simp only [duh,map_add]
  rw [integral_add (cf.intervalIntegrable 0 r) (cg.intervalIntegrable 0 r),map_add]

theorem duh_smul (A : V →L[ℝ] V) (c : ℝ) (f : ℝ → V) (r : ℝ) :
    duh A (fun u => c • f u) r=c • duh A f r := by
  simp only [duh,map_smul,intervalIntegral.integral_smul]
end

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The time-square estimate of a rise.** If the propagated test is read by
`𝖱^*` with `∫_0^r‖𝖱^*(e^{tA})^*x‖²dt≤K‖x‖²`, then
`‖∫_0^re^{(r-u)A}𝖱g(u)du‖²≤K∫_0^r‖g‖²`. -/
theorem duh_rise_sq (A : F →L[ℝ] F) (R : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) {r K : ℝ}
    (hr : 0 ≤ r) (hK : 0<K)
    (hread : ∀ x,∫ t in (0)..r,‖ContinuousLinearMap.adjoint R
      (ContinuousLinearMap.adjoint (NormedSpace.exp (t • A)) x)‖^2 ≤ K*‖x‖^2) :
    ‖duh A (fun u => R (g u)) r‖^2 ≤ K*∫ u in (0)..r,‖g u‖^2 := by
  have cRg : Continuous fun u => R (g u) := R.continuous.comp hg
  rw [duh_eq A cRg r]
  set w := ∫ u in (0)..r,NormedSpace.exp ((r-u) • A) (R (g u))
  set a : ℝ → E := fun u => ContinuousLinearMap.adjoint R
    (ContinuousLinearMap.adjoint (NormedSpace.exp ((r-u) • A)) w)
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • A) :=
    (exp_cont A).comp (continuous_const.sub continuous_id)
  have cf : Continuous fun u => NormedSpace.exp ((r-u) • A) (R (g u)) := ce.clm_apply cRg
  have ca : Continuous a := by
    have : Continuous fun u : ℝ => ContinuousLinearMap.adjoint (NormedSpace.exp ((r-u) • A)) :=
      (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=F) (F:=F)).continuous.comp ce
    exact (ContinuousLinearMap.adjoint R).continuous.comp (this.clm_apply continuous_const)
  -- `‖w‖²=∫⟪a(u),g(u)⟫`
  have e1 : ‖w‖^2=∫ u in (0)..r,⟪a u,g u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have := (ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ w) (cf.intervalIntegrable (μ:=MeasureTheory.volume) 0 r)).symm
    simp only [innerSL_apply_apply] at this
    conv_lhs => rw [show ⟪w,w⟫_ℝ=⟪w,∫ u in (0)..r,NormedSpace.exp ((r-u) • A) (R (g u))⟫_ℝ from rfl,this]
    refine integral_congr fun u _ => ?_
    simp only [a,ContinuousLinearMap.adjoint_inner_left]
  -- `∫‖a‖²≤K‖w‖²` by the substitution `t=r-u`
  have e2 : ∫ u in (0)..r,‖a u‖^2 ≤ K*‖w‖^2 := by
    have hs := intervalIntegral.integral_comp_sub_left (fun t => ‖ContinuousLinearMap.adjoint R
      (ContinuousLinearMap.adjoint (NormedSpace.exp (t • A)) w)‖^2) (a:=0) (b:=r) r
    simp only [sub_zero,sub_self] at hs
    simp only [a]; rw [hs]; exact hread w
  -- `2⟪a,g⟫≤‖a‖²/K+K‖g‖²`
  have pt : ∀ u,⟪a u,g u⟫_ℝ ≤ (‖a u‖^2/K+K*‖g u‖^2)/2 := by
    intro u
    have h1 := real_inner_le_norm (a u) (g u)
    have h2 : 0 ≤ (‖a u‖/Real.sqrt K-Real.sqrt K*‖g u‖)^2 := sq_nonneg _
    have hk : Real.sqrt K^2=K := Real.sq_sqrt hK.le
    have hk0 : 0<Real.sqrt K := Real.sqrt_pos.2 hK
    have : (‖a u‖/Real.sqrt K-Real.sqrt K*‖g u‖)^2=‖a u‖^2/K+K*‖g u‖^2-2*(‖a u‖*‖g u‖) := by
      field_simp; rw [hk]; ring
    nlinarith
  have cg2 : Continuous fun u => ‖g u‖^2 := hg.norm.pow 2
  have ca2 : Continuous fun u => ‖a u‖^2 := ca.norm.pow 2
  have cin : Continuous fun u => ⟪a u,g u⟫_ℝ := ca.inner hg
  have i1 : ∫ u in (0)..r,⟪a u,g u⟫_ℝ ≤ ∫ u in (0)..r,(‖a u‖^2/K+K*‖g u‖^2)/2 :=
    integral_mono_on hr (cin.intervalIntegrable _ _)
      (((ca2.div_const K).add (continuous_const.mul cg2)).div_const 2 |>.intervalIntegrable _ _) fun u _ => pt u
  have i2 : ∫ u in (0)..r,(‖a u‖^2/K+K*‖g u‖^2)/2=
      ((∫ u in (0)..r,‖a u‖^2)/K+K*∫ u in (0)..r,‖g u‖^2)/2 := by
    have ia : IntervalIntegrable (fun u => ‖a u‖^2/K) MeasureTheory.volume 0 r :=
      (ca2.div_const K).intervalIntegrable _ _
    have ib : IntervalIntegrable (fun u => K*‖g u‖^2) MeasureTheory.volume 0 r :=
      (continuous_const.mul cg2).intervalIntegrable _ _
    rw [integral_div,integral_add ia ib,integral_div,
      intervalIntegral.integral_const_mul K (fun u => ‖g u‖^2)]
  have i3 : (∫ u in (0)..r,‖a u‖^2)/K ≤ ‖w‖^2 := by
    rw [div_le_iff₀ hK]; linarith
  rw [e1]; rw [e1] at i3
  linarith
end


section rec
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0}

/-- `Z_{i+1,0}=∫_0^re^{(r-u)A_{i+1}}R_iZ_{i,0}`. -/
theorem recZ_succ_zero (i : ℕ) : recZ A Pc Rs b0 src (i+1) 0=duh (A (i+1)) (fun u => Rs i (recZ A Pc Rs b0 src i 0 u)) :=
  rfl

/-- `Z_{i+1,l+1}`: the rise of `Z_{i,l+1}` plus the insertion into `Z_{i+1,l}`. -/
theorem recZ_succ_succ (hs : Continuous src) (i l : ℕ) (r : ℝ) :
    recZ A Pc Rs b0 src (i+1) (l+1) r=duh (A (i+1)) (fun u => Rs i (recZ A Pc Rs b0 src i (l+1) u)) r+
      duh (A (i+1)) (fun u => b0 • Pc (i+1) (recZ A Pc Rs b0 src (i+1) l u)) r :=
  duh_add _ ((Rs i).continuous.comp (recZ_cont A Pc Rs b0 hs i (l+1)))
    (((Pc (i+1)).continuous.comp (recZ_cont A Pc Rs b0 hs (i+1) l)).const_smul b0) r
end rec

end SlabHeat3D.FiniteMin
