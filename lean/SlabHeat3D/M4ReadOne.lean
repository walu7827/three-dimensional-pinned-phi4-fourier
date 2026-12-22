import SlabHeat3D.M4Stationary
import SlabHeat3D.M4Schur
import Mathlib.Analysis.Calculus.MeanValue

/-!
# M4: le:gr-read (i), abstract form

growing.tex, Lemma le:gr-read (i): `∫_0^n‖D_IU(t)^{⊗3}f‖²dt≤C‖f‖²`.
Proof: "put the three linear quantities on three independent stationary
harmonic paths; the two-time kernel of the reading is the entrywise product of
three such matrices, whose absolute row and column sums are at most
`Cϱ(|t-u|)` (one maximal entry, two square sums). Schur's test in time and
projection to the initial state give (i)."

With `X(t)=e^{tA}` (`A+Aᵀ=-2diag γ`, `γ≥0`) and reading columns `c_k(i)`, the
reading of `f` at time `t` is `∑_x∏_kX(t)c_k(i)(x_k)f(x)` (`readOne`).
`stat` is the stationary entry `X(|u-t|)·`. The hypotheses are one maximal entry
`|stat(c_0(i),c_0(i'))|≤ϱ(|u-t|)` and two square sums `≤β` (rows and columns),
and the conclusion is `∫_0^N∑_i readOne²≤2βR‖f‖²` with `∫_0^Nϱ≤R`.
-/

namespace SlabHeat3D.FiniteMin
open Matrix MeasureTheory intervalIntegral
set_option linter.unusedSectionVars false

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The stationary entry: `X(u-t)c·c'` for `t≤u`, `X(t-u)c'·c` otherwise. -/
noncomputable def stat (A : Matrix σ σ ℝ) (c c' : σ → ℝ) (u t : ℝ) : ℝ :=
  if t ≤ u then mflow A (u-t) c ⬝ᵥ c' else mflow A (t-u) c' ⬝ᵥ c

theorem stat_continuous (A : Matrix σ σ ℝ) (c c' : σ → ℝ) :
    Continuous fun p : ℝ × ℝ => stat A c c' p.1 p.2 := by
  unfold stat
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_fst fun p hp => ?_
  · exact continuous_finset_sum _ fun x _ =>
      ((mflow_coord_continuous A c x).comp (continuous_fst.sub continuous_snd)).mul continuous_const
  · exact continuous_finset_sum _ fun x _ =>
      ((mflow_coord_continuous A c' x).comp (continuous_snd.sub continuous_fst)).mul continuous_const
  · rw [hp,sub_self,mflow_zero,mflow_zero,dotProduct_comm]

theorem leg_kernel_full (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    (c c' : σ → ℝ) {u t N : ℝ} (hu : u ∈ Set.Icc 0 N) (ht : t ∈ Set.Icc 0 N) :
    ∫ s in (-1)..N,∑ x,dil A γ c u s x*dil A γ c' t s x=stat A c c' u t := by
  unfold stat
  by_cases h : t ≤ u
  · rw [if_pos h]; exact leg_kernel A γ hA hγ c c' ht.1 h hu.2
  · rw [if_neg h,← leg_kernel A γ hA hγ c' c hu.1 (le_of_not_ge h) ht.2]
    congr 1; funext s
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

variable {ι : Type*} [Fintype ι]

theorem legG_kernel (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (c : Fin m → ι → σ → ℝ) (k : Fin m) (i i' : ι) (z : ℝ × ℝ) :
    ∫ y,legG A γ N c k i i' z y ∂(volume.restrict (Set.Ioc (-1:ℝ) N))=
      stat A (c k i) (c k i') (clampU N z.1) (clampU N z.2) := by
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← leg_kernel_full A γ hA hγ _ _ (clampU_mem hN z.1) (clampU_mem hN z.2)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by linarith)] at hy
  simp only [legG,dilc,clampS_of_mem hy]

/-- `∫_0^Nϱ(|u-t|)dt≤2∫_0^Nϱ`. -/
theorem rho_row {ρ : ℝ → ℝ} (hρc : Continuous ρ) (hρ0 : ∀ x,0 ≤ ρ x) {N u : ℝ}
    (hu : u ∈ Set.Icc 0 N) : ∫ t in (0)..N,ρ |u-t| ≤ 2*∫ t in (0)..N,ρ t := by
  have ci : ∀ a b,IntervalIntegrable (fun t => ρ |u-t|) volume a b := fun a b =>
    (hρc.comp (continuous_const.sub continuous_id).abs).intervalIntegrable _ _
  have cρ : ∀ a b,IntervalIntegrable ρ volume a b := fun a b => hρc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci 0 u) (ci u N)]
  have e1 : ∫ t in (0)..u,ρ |u-t|=∫ t in (0)..u,ρ t := by
    rw [intervalIntegral.integral_congr (g:=fun t => ρ (u-t)) fun t ht => by
      rw [Set.uIcc_of_le hu.1] at ht; simp only [abs_of_nonneg (sub_nonneg.2 ht.2)]]
    rw [intervalIntegral.integral_comp_sub_left (fun t => ρ t) u]; simp
  have e2 : ∫ t in u..N,ρ |u-t|=∫ t in (0)..(N-u),ρ t := by
    rw [intervalIntegral.integral_congr (g:=fun t => ρ (t-u)) fun t ht => by
      rw [Set.uIcc_of_le hu.2] at ht; rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 ht.1)]]
    rw [intervalIntegral.integral_comp_sub_right (fun t => ρ t) u]; simp
  have m1 : ∫ t in (0)..u,ρ t ≤ ∫ t in (0)..N,ρ t :=
    intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      (Filter.Eventually.of_forall fun t => hρ0 t) (cρ 0 N)
  have m2 : ∫ t in (0)..(N-u),ρ t ≤ ∫ t in (0)..N,ρ t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith [hu.2]) (by linarith [hu.1])
      (Filter.Eventually.of_forall fun t => hρ0 t) (cρ 0 N)
  rw [e1,e2]; linarith

/-- **Schur's test for a two-time kernel with row and column sums `βϱ(|u-t|)`.** -/
theorem schur_two_time (a : ι → ℝ → ℝ) (ha : ∀ i,Continuous (a i)) (K : ι → ι → ℝ → ℝ → ℝ)
    (hK : ∀ i i',Continuous fun p : ℝ × ℝ => K i i' p.1 p.2) {ρ : ℝ → ℝ} (hρc : Continuous ρ)
    (hρ0 : ∀ x,0 ≤ ρ x) {N R β : ℝ} (hN : 0 ≤ N) (hR : ∫ t in (0)..N,ρ t ≤ R) (hβ : 0 ≤ β)
    (hrow : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i,∑ i',|K i i' u t| ≤ β*ρ |u-t|)
    (hcol : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i',∑ i,|K i i' u t| ≤ β*ρ |u-t|) :
    ∫ u in (0)..N,∫ t in (0)..N,∑ i,∑ i',a i u*a i' t*K i i' u t ≤
      2*β*R*∫ u in (0)..N,∑ i,a i u^2 := by
  set S : ℝ → ℝ := fun v => ∑ i,a i v^2
  have cS : Continuous S := continuous_finset_sum _ fun i _ => (ha i).pow 2
  have cρ2 : Continuous fun p : ℝ × ℝ => ρ |p.1-p.2| := hρc.comp (continuous_fst.sub continuous_snd).abs
  have cF : Continuous fun p : ℝ × ℝ => ∑ i,∑ i',a i p.1*a i' p.2*K i i' p.1 p.2 :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun i' _ =>
      (((ha i).comp continuous_fst).mul ((ha i').comp continuous_snd)).mul (hK i i')
  have cG : Continuous fun p : ℝ × ℝ => β/2*ρ |p.1-p.2| *(S p.1+S p.2) :=
    (continuous_const.mul cρ2).mul ((cS.comp continuous_fst).add (cS.comp continuous_snd))
  -- pointwise
  have hpt : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,
      ∑ i,∑ i',a i u*a i' t*K i i' u t ≤ β/2*ρ |u-t| *(S u+S t) := by
    intro u hu t ht
    have h1 : ∀ i i',a i u*a i' t*K i i' u t ≤ |K i i' u t| *(a i u^2/2)+|K i i' u t| *(a i' t^2/2) := by
      intro i i'
      have := abs_nonneg (K i i' u t)
      have e : a i u*a i' t*K i i' u t ≤ |a i u*a i' t| *|K i i' u t| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_mul_abs_self (a i u),abs_mul_abs_self (a i' t),
        sq_nonneg (|a i u|-|a i' t|),abs_mul (a i u) (a i' t),mul_nonneg this (sq_nonneg (|a i u|-|a i' t|))]
    calc ∑ i,∑ i',a i u*a i' t*K i i' u t
        ≤ ∑ i,∑ i',(|K i i' u t| *(a i u^2/2)+|K i i' u t| *(a i' t^2/2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
      _ = ∑ i,(∑ i',|K i i' u t|)*(a i u^2/2)+∑ i',(∑ i,|K i i' u t|)*(a i' t^2/2) := by
          simp only [Finset.sum_add_distrib,Finset.sum_mul]
          congr 1
          exact Finset.sum_comm
      _ ≤ ∑ i,(β*ρ |u-t|)*(a i u^2/2)+∑ i',(β*ρ |u-t|)*(a i' t^2/2) := by
          gcongr with i _ i' _
          · exact hrow u hu t ht i
          · exact hcol u hu t ht i'
      _ = β/2*ρ |u-t| *(S u+S t) := by
          simp only [S,← Finset.mul_sum,Finset.sum_div]
          rw [← Finset.sum_div,← Finset.sum_div]; ring
  -- integrate
  have step1 : ∫ u in (0)..N,∫ t in (0)..N,∑ i,∑ i',a i u*a i' t*K i i' u t ≤
      ∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *(S u+S t) := by
    refine intervalIntegral.integral_mono_on hN ?_ ?_ fun u hu => ?_
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF 0 N).intervalIntegrable _ _
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0 N).intervalIntegrable _ _
    · refine intervalIntegral.integral_mono_on hN ?_ ?_ fun t ht => hpt u hu t ht
      · exact (cF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (cG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have cA : Continuous fun p : ℝ × ℝ => β/2*ρ |p.1-p.2| *S p.1 :=
    (continuous_const.mul cρ2).mul (cS.comp continuous_fst)
  have cB : Continuous fun p : ℝ × ℝ => β/2*ρ |p.1-p.2| *S p.2 :=
    (continuous_const.mul cρ2).mul (cS.comp continuous_snd)
  have split : ∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *(S u+S t)=
      (∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *S u)+∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *S t := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cA 0 N).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cB 0 N).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_add (f:=fun t => β/2*ρ |u-t| * S u) (g:=fun t => β/2*ρ |u-t| * S t)
      (by exact (cA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (by exact (cB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    congr 1; funext t; ring
  -- each half is at most `βR∫S`
  have half : ∀ v ∈ Set.Icc 0 N,∫ t in (0)..N,β/2*ρ |v-t| ≤ β*R := by
    intro v hv
    rw [intervalIntegral.integral_const_mul]
    have := rho_row hρc hρ0 hv
    nlinarith
  have hA : ∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *S u ≤ ∫ u in (0)..N,β*R*S u := by
    refine intervalIntegral.integral_mono_on hN
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cA 0 N).intervalIntegrable _ _)
      ((continuous_const.mul cS).intervalIntegrable _ _) fun u hu => ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (half u hu) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hB : ∫ u in (0)..N,∫ t in (0)..N,β/2*ρ |u-t| *S t ≤ ∫ t in (0)..N,β*R*S t := by
    have cB' : Continuous (Function.uncurry fun t u => β/2*ρ |u-t| * S t) :=
      (continuous_const.mul (hρc.comp (continuous_snd.sub continuous_fst).abs)).mul (cS.comp continuous_fst)
    rw [interval_swap hN (fun t u => β/2*ρ |u-t| * S t) cB']
    refine intervalIntegral.integral_mono_on hN
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cB' 0 N).intervalIntegrable _ _)
      ((continuous_const.mul cS).intervalIntegrable _ _) fun t ht => ?_
    rw [intervalIntegral.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [intervalIntegral.integral_congr (g:=fun u => β/2*ρ |t-u|) fun u _ => by
      simp only [abs_sub_comm]]
    exact half t ht
  have eS : ∫ u in (0)..N,β*R*S u=β*R*∫ u in (0)..N,S u := intervalIntegral.integral_const_mul _ _
  linarith

theorem clamp2_bound {N : ℝ} (hN : 0 ≤ N) (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    ∃ B,∀ z : ℝ × ℝ,|g (clampU N z.1,clampU N z.2)| ≤ B := by
  obtain ⟨b,hb⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=N)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=N))).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨b,fun z => by simpa using hb _ ⟨clampU_mem hN z.1,clampU_mem hN z.2⟩⟩

/-- **le:gr-read (i), abstract form.** -/
theorem gr_read_one (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    {N : ℝ} (hN : 0 ≤ N) (c : Fin 3 → ι → σ → ℝ) (f : (Fin 3 → σ) → ℝ) {ρ : ℝ → ℝ}
    (hρc : Continuous ρ) (hρ0 : ∀ x,0 ≤ ρ x) {R β : ℝ} (hR : ∫ t in (0)..N,ρ t ≤ R) (hβ : 0 ≤ β)
    (hρ : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i i',|stat A (c 0 i) (c 0 i') u t| ≤ ρ |u-t|)
    (hsq : ∀ k : Fin 3,k ≠ 0 → ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,
      (∀ i,∑ i',stat A (c k i) (c k i') u t^2 ≤ β) ∧ ∀ i',∑ i,stat A (c k i) (c k i') u t^2 ≤ β) :
    ∫ t in (0)..N,∑ i,(∑ x,(∏ k,mflow A t (c k i) (x k))*f x)^2 ≤ 2*β*R*∑ x,f x^2 := by
  set a : ι → ℝ → ℝ := fun i t => ∑ x,(∏ k,mflow A t (c k i) (x k))*f x with ha_def
  have ha : ∀ i,Continuous (a i) := fun i => continuous_finset_sum _ fun x _ =>
    (continuous_finset_prod _ fun k _ => mflow_coord_continuous A (c k i) (x k)).mul continuous_const
  have ha' : ∀ i,Continuous fun u => a i (clampU N u) := fun i => (ha i).comp (clampU_cont N)
  set I := ∫ t in (0)..N,∑ i,a i t^2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hN fun t _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  set μN := volume.restrict (Set.Ioc (0:ℝ) N)
  set Ψ : (Fin 3 → σ) → ℝ := fun x => ∫ u,∑ i,a i (clampU N u)*∏ k,mflow A (clampU N u) (c k i) (x k) ∂μN
  have cG : ∀ x : Fin 3 → σ,Continuous fun u => ∑ i,a i (clampU N u)*∏ k,mflow A (clampU N u) (c k i) (x k) :=
    fun x => continuous_finset_sum _ fun i _ => (ha' i).mul (continuous_finset_prod _ fun k _ =>
      (mflow_coord_continuous A (c k i) (x k)).comp (clampU_cont N))
  -- (A) `I=∑f Ψ`
  have hclampI : I=∫ u in (0)..N,∑ i,a i (clampU N u)^2 :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hN] at hu; simp only [clampU_of_mem hu]
  have hIΨ : I=∑ x,f x*Ψ x := by
    rw [hclampI,intervalIntegral.integral_of_le hN]
    have e0 : ∀ u,∑ i,a i (clampU N u)^2=
        ∑ x,f x*(∑ i,a i (clampU N u)*∏ k,mflow A (clampU N u) (c k i) (x k)) := by
      intro u
      simp only [sq,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [ha_def]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [e0]
    rw [MeasureTheory.integral_finset_sum _ fun x _ =>
      (((cG x).integrableOn_Icc (a:=0) (b:=N)).mono_set Set.Ioc_subset_Icc_self).const_mul _]
    exact Finset.sum_congr rfl fun x _ => MeasureTheory.integral_const_mul _ _
  -- (B) Cauchy-Schwarz
  have hCS : I^2 ≤ (∑ x,f x^2)*∑ x,Ψ x^2 := by
    rw [hIΨ]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- (C) projection to the initial state and the box identity
  set K : ι → ι → ℝ → ℝ → ℝ := fun i i' u t => ∏ k,stat A (c k i) (c k i') (clampU N u) (clampU N t)
  have hK : ∀ i i',Continuous fun p : ℝ × ℝ => K i i' p.1 p.2 := fun i i' =>
    continuous_finset_prod _ fun k _ => (stat_continuous A (c k i) (c k i')).comp
      (((clampU_cont N).comp continuous_fst).prodMk ((clampU_cont N).comp continuous_snd))
  set g : ℝ × ℝ → ℝ := fun p => ∑ i,∑ i',a i p.1*a i' p.2*∏ k,stat A (c k i) (c k i') p.1 p.2
  have cg : Continuous g := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun i' _ =>
    (((ha i).comp continuous_fst).mul ((ha i').comp continuous_snd)).mul
      (continuous_finset_prod _ fun k _ => stat_continuous A (c k i) (c k i'))
  have hQ : ∑ x,Ψ x^2 ≤ ∫ u in (0)..N,∫ t in (0)..N,∑ i,∑ i',a i (clampU N u)*a i' (clampU N t)*K i i' u t := by
    have h1 := box_G (A:=A) (γ:=γ) (c:=c) (a:=a) hN ha
    rw [box_main hN ha] at h1
    refine h1.trans (le_of_eq ?_)
    have e1 : ∀ z : ℝ × ℝ,(∑ i,∑ i',a i (clampU N z.1)*a i' (clampU N z.2)*
        ∏ k,∫ y,legG A γ N c k i i' z y ∂(volume.restrict (Set.Ioc (-1:ℝ) N)))=g (clampU N z.1,clampU N z.2) := by
      intro z
      simp only [g,legG_kernel A γ hA hγ hN]
    simp_rw [e1]
    have cgc : Continuous fun z : ℝ × ℝ => g (clampU N z.1,clampU N z.2) :=
      cg.comp (((clampU_cont N).comp continuous_fst).prodMk ((clampU_cont N).comp continuous_snd))
    obtain ⟨B,hB⟩ := clamp2_bound hN g cg
    rw [integral_prod _ (integrable_of_meas_bound cgc.measurable B hB),intervalIntegral.integral_of_le hN]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_le hN]
  -- (D) Schur
  have hrow : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i,∑ i',|K i i' u t| ≤ β*ρ |u-t| := by
    intro u hu t ht i
    simp only [K,clampU_of_mem hu,clampU_of_mem ht,Fin.prod_univ_three,abs_mul]
    have h1 := (hsq 1 (by decide) u hu t ht).1 i
    have h2 := (hsq 2 (by decide) u hu t ht).1 i
    calc ∑ i',|stat A (c 0 i) (c 0 i') u t| *|stat A (c 1 i) (c 1 i') u t| *|stat A (c 2 i) (c 2 i') u t|
        ≤ ∑ i',ρ |u-t| *((stat A (c 1 i) (c 1 i') u t^2+stat A (c 2 i) (c 2 i') u t^2)/2) := by
          refine Finset.sum_le_sum fun i' _ => ?_
          rw [mul_assoc]
          refine mul_le_mul (hρ u hu t ht i i') ?_ (by positivity) (hρ0 _)
          nlinarith [sq_nonneg (|stat A (c 1 i) (c 1 i') u t|-|stat A (c 2 i) (c 2 i') u t|),
            sq_abs (stat A (c 1 i) (c 1 i') u t),sq_abs (stat A (c 2 i) (c 2 i') u t)]
      _ = ρ |u-t| *((∑ i',stat A (c 1 i) (c 1 i') u t^2+∑ i',stat A (c 2 i) (c 2 i') u t^2)/2) := by
          rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
      _ ≤ ρ |u-t| *((β+β)/2) := mul_le_mul_of_nonneg_left (by linarith) (hρ0 _)
      _ = β*ρ |u-t| := by ring
  have hcol : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i',∑ i,|K i i' u t| ≤ β*ρ |u-t| := by
    intro u hu t ht i'
    simp only [K,clampU_of_mem hu,clampU_of_mem ht,Fin.prod_univ_three,abs_mul]
    have h1 := (hsq 1 (by decide) u hu t ht).2 i'
    have h2 := (hsq 2 (by decide) u hu t ht).2 i'
    calc ∑ i,|stat A (c 0 i) (c 0 i') u t| *|stat A (c 1 i) (c 1 i') u t| *|stat A (c 2 i) (c 2 i') u t|
        ≤ ∑ i,ρ |u-t| *((stat A (c 1 i) (c 1 i') u t^2+stat A (c 2 i) (c 2 i') u t^2)/2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_assoc]
          refine mul_le_mul (hρ u hu t ht i i') ?_ (by positivity) (hρ0 _)
          nlinarith [sq_nonneg (|stat A (c 1 i) (c 1 i') u t|-|stat A (c 2 i) (c 2 i') u t|),
            sq_abs (stat A (c 1 i) (c 1 i') u t),sq_abs (stat A (c 2 i) (c 2 i') u t)]
      _ = ρ |u-t| *((∑ i,stat A (c 1 i) (c 1 i') u t^2+∑ i,stat A (c 2 i) (c 2 i') u t^2)/2) := by
          rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
      _ ≤ ρ |u-t| *((β+β)/2) := mul_le_mul_of_nonneg_left (by linarith) (hρ0 _)
      _ = β*ρ |u-t| := by ring
  have hS := schur_two_time (fun i u => a i (clampU N u)) ha' K hK hρc hρ0 hN hR hβ hrow hcol
  rw [← hclampI] at hS
  have hQI : ∑ x,Ψ x^2 ≤ 2*β*R*I := hQ.trans hS
  -- conclude
  have hf0 : 0 ≤ ∑ x,f x^2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h3 : I^2 ≤ (∑ x,f x^2)*(2*β*R*I) := hCS.trans (mul_le_mul_of_nonneg_left hQI hf0)
  change I ≤ _
  rcases hI0.lt_or_eq with hpos|hzero
  · nlinarith
  · rw [← hzero]; have : 0 ≤ R := le_trans (intervalIntegral.integral_nonneg hN fun t _ => hρ0 t) hR
    positivity

/-! ### Duality, contraction and square sums from a Bessel bound -/

theorem mflow_dual (A : Matrix σ σ ℝ) (t : ℝ) (v w : σ → ℝ) :
    mflow A t v ⬝ᵥ w=v ⬝ᵥ mflow Aᵀ t w := by
  let g := fun s => mflow A s v ⬝ᵥ mflow Aᵀ (t-s) w
  have hd : ∀ s,HasDerivAt g 0 s := by
    intro s
    have st : HasDerivAt (fun r : ℝ => t-r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub t
    have hY := (mflow_deriv Aᵀ w (t-s)).scomp s st
    have a (x : σ) : HasDerivAt (fun r => mflow A r v x) ((A *ᵥ mflow A s v) x) s :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : σ => ℝ) x).hasFDerivAt.comp_hasDerivAt s (mflow_deriv A v s)
    have b (x : σ) : HasDerivAt (fun r => mflow Aᵀ (t-r) w x) (-((Aᵀ *ᵥ mflow Aᵀ (t-s) w) x)) s := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : σ => ℝ) x).hasFDerivAt.comp_hasDerivAt s hY
    have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => (a x).mul (b x))
    convert H using 1
    simp only [mul_neg]
    change 0=∑ x,((A *ᵥ mflow A s v) x*mflow Aᵀ (t-s) w x+-(mflow A s v x*(Aᵀ *ᵥ mflow Aᵀ (t-s) w) x))
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
    change 0=(A *ᵥ mflow A s v) ⬝ᵥ mflow Aᵀ (t-s) w+-(mflow A s v ⬝ᵥ (Aᵀ *ᵥ mflow Aᵀ (t-s) w))
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm (A *ᵥ _)]; ring
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [g,mflow_zero] using e

theorem mflow_contract (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    {t : ℝ} (ht : 0 ≤ t) (c : σ → ℝ) : mflow A t c ⬝ᵥ mflow A t c ≤ c ⬝ᵥ c := by
  have h := flow_dissipation A γ hA c c t
  have : 0 ≤ ∫ s in (0)..t,noiseForm γ (mflow A s c) (mflow A s c) :=
    intervalIntegral.integral_nonneg ht fun s _ => Finset.sum_nonneg fun x _ => by
      rw [mul_assoc]; exact mul_nonneg (hγ x) (mul_self_nonneg _)
  linarith

theorem transpose_dissipative (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) :
    Aᵀ+Aᵀᵀ=-2 • diagonal γ := by rw [transpose_transpose,add_comm,hA]

/-- **Square sums from a Bessel bound.** -/
theorem stat_sq_bessel (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    (c : ι → σ → ℝ) {b L : ℝ} (hb0 : 0 ≤ b) (hb : ∀ v,∑ i,(v ⬝ᵥ c i)^2 ≤ b*(v ⬝ᵥ v))
    (hL : ∀ i,c i ⬝ᵥ c i ≤ L) (u t : ℝ) :
    (∀ i,∑ i',stat A (c i) (c i') u t^2 ≤ b*L) ∧ ∀ i',∑ i,stat A (c i) (c i') u t^2 ≤ b*L := by
  have hX : ∀ τ,0 ≤ τ → ∀ i,∑ i',(mflow A τ (c i) ⬝ᵥ c i')^2 ≤ b*L := fun τ hτ i =>
    (hb _).trans (mul_le_mul_of_nonneg_left ((mflow_contract A γ hA hγ hτ _).trans (hL i)) hb0)
  have hY : ∀ τ,0 ≤ τ → ∀ i,∑ i',(mflow A τ (c i') ⬝ᵥ c i)^2 ≤ b*L := by
    intro τ hτ i
    simp_rw [mflow_dual,dotProduct_comm (c _)]
    exact (hb _).trans (mul_le_mul_of_nonneg_left
      ((mflow_contract Aᵀ γ (transpose_dissipative A γ hA) hγ hτ _).trans (hL i)) hb0)
  unfold stat
  by_cases h : t ≤ u
  · simp only [if_pos h]
    exact ⟨fun i => hX _ (sub_nonneg.2 h) i,fun i' => hY _ (sub_nonneg.2 h) i'⟩
  · simp only [if_neg h]
    exact ⟨fun i => hY _ (sub_nonneg.2 (le_of_not_ge h)) i,fun i' => hX _ (sub_nonneg.2 (le_of_not_ge h)) i'⟩

/-- The stationary entry of the adjoint propagation swaps the two columns. -/
theorem stat_transpose (A : Matrix σ σ ℝ) (c c' : σ → ℝ) (u t : ℝ) :
    stat Aᵀ c c' u t=stat A c' c u t := by
  unfold stat
  have e : ∀ τ (v w : σ → ℝ),mflow Aᵀ τ v ⬝ᵥ w=mflow A τ w ⬝ᵥ v := fun τ v w => by
    rw [dotProduct_comm,← transpose_transpose A,← mflow_dual,transpose_transpose]
  split_ifs <;> rw [e]

end SlabHeat3D.FiniteMin
