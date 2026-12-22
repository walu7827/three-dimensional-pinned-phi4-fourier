import SlabHeat3D.ZeroGrid

/-! # M3, Lemma le:return-positive: the zero-fibre grid symbols sample the continuum

Paper (proof of Lemma le:return-positive): "the normalizations of the two
ascents give probability weights for both the kernel and the free sum.
Hence the cross part is a Riemann sum of a continuous kernel, uniformly in
`t` in compact sets".

The continuum cross kernel at total momentum zero is
`-9[(L*L)(x-y)cos(t(Ω(x)-Ω(y)))-(L*L)(x+y)cos(t(Ω(x)+Ω(y)))]/(Ω(x)Ω(y))` with the
link `L=cos(tΩ)/Ω²`; the grid kernel has the same form with `sqSym`, the grid
self-convolution of `L`, which is a Riemann sum of `L*L`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 waveLaw
local notation "KS" => C(SlabWave × SlabWave,ℂ)

variable {ν : ℝ}

/-- The link `cos(uΩ)/Ω²` on the wave torus. -/
def linkW (ν u : ℝ) (w : SlabWave) : ℂ :=
  (Real.cos (u*bareFrequency ν (0,w)):ℂ)/(bareFrequency ν (0,w):ℂ)^2

theorem omega_neg (ν : ℝ) (w : SlabWave) : bareFrequency ν (0,-w)=bareFrequency ν (0,w) := by
  rw [show ((0:ℝ),-w)=reverseWave (0,w) from rfl,reverse_frequency]

theorem linkW_neg (ν u : ℝ) (w : SlabWave) : linkW ν u (-w)=linkW ν u w := by
  simp only [linkW,omega_neg]

theorem linkW_cont (p : 0<ν) (u : ℝ) : Continuous (linkW ν u) := by
  have a : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) := EulerSum.omega_cont205 ν
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul a))).div
    ((Complex.continuous_ofReal.comp a).pow 2) (fun x =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,x)).ne'))

theorem legPhase_true (ν u : ℝ) (w : SlabWave) :
    legPhase ν u true w=(Real.cos (u*bareFrequency ν (0,w)):ℂ)+
      (Real.sin (u*bareFrequency ν (0,w)):ℂ)*Complex.I := by
  rw [legPhase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [waveSign,if_true,one_mul,mul_comm u]

theorem legPhase_false (ν u : ℝ) (w : SlabWave) :
    legPhase ν u false w=(Real.cos (u*bareFrequency ν (0,w)):ℂ)-
      (Real.sin (u*bareFrequency ν (0,w)):ℂ)*Complex.I := by
  rw [legPhase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [waveSign,Bool.false_eq_true,if_false,neg_mul,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg,mul_comm u]
  ring_nf

theorem freeC_sum (p : 0<ν) (u : ℝ) (w : SlabWave) : ∑ s,freeC p s false u w=2*linkW ν u w := by
  rw [Fintype.sum_bool]
  simp only [freeC_apply,wrefl,Bool.false_eq_true,if_false,bareWeightedLeg,legPhase_true,legPhase_false,linkW]
  ring

theorem conv_sum (p : 0<ν) (u : ℝ) (w : SlabWave) :
    ∑ s₁,∑ s₂,wconv (freeC p s₁ false u) (freeC p s₂ false u) w=4*wconv (linkW ν u) (linkW ν u) w := by
  have i (s₁ s₂ : Bool) : Integrable (fun z => freeC p s₁ false u z*freeC p s₂ false u (w-z)) waveLaw :=
    ((freeC p s₁ false u).continuous.mul ((freeC p s₂ false u).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold wconv
  simp_rw [← integral_finset_sum _ (fun s₂ _ => i _ s₂)]
  rw [← integral_finset_sum _ (fun s₁ _ => integrable_finset_sum _ (fun s₂ _ => i s₁ s₂)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Finset.sum_mul_sum,freeC_sum,freeC_sum]
  ring

theorem wconv_even {φ ψ : SlabWave → ℂ} (hφ : ∀ w,φ (-w)=φ w) (hψ : ∀ w,ψ (-w)=ψ w) (w : SlabWave) :
    wconv φ ψ (-w)=wconv φ ψ w := by
  unfold wconv
  rw [← (show MeasurePreserving (MeasurableEquiv.neg SlabWave) waveLaw waveLaw from
    wave_neg_preserving).integral_comp' (fun z => φ z*ψ (-w-z))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [MeasurableEquiv.neg_apply]
  rw [hφ,show -w- -z=-(w-z) by abel,hψ]

theorem testedC_neg (p : 0<ν) (s : Bool) (u : ℝ) (w : SlabWave) :
    testedC p s false u (-w)=testedC p s false u w := by
  have := congrArg (fun F : C(SlabWave,ℂ) => F w) (testedC_even p s true u)
  simpa [testedC_apply,wrefl] using this

theorem atomK_eval (p : 0<ν) (u : ℝ) (rl rr a b c d : Bool) (x y : SlabWave) :
    atomK p u rl rr a b c d (x,y)=testedC p a false u x*
      wconv (freeC p c false u) (freeC p d false u) (wrefl rl x+wrefl rr y)*testedC p b false u y := by
  rw [atomK,crossK_apply]
  simp only [convC,ContinuousMap.coe_mk]
  cases rl <;> cases rr <;> simp [wrefl,testedC_neg]

theorem zeroAtom_sum (p : 0<ν) (u : ℝ) (rl rr a b : Bool) (x y : SlabWave) :
    ∑ s₁,∑ s₂,atomK p u rl rr a b s₁ s₂ (x,y)=testedC p a false u x*
      (4*wconv (linkW ν u) (linkW ν u) (wrefl rl x+wrefl rr y))*testedC p b false u y := by
  simp_rw [atomK_eval]
  rw [← conv_sum p u]
  simp only [Finset.mul_sum,Finset.sum_mul]

/-- **The cross kernel at total momentum zero in closed form.** -/
theorem zeroK_eq (p : 0<ν) (u : ℝ) (x y : SlabWave) :
    zeroK p u (x,y)=-9*((bareFrequency ν (0,x):ℂ)⁻¹*(bareFrequency ν (0,y):ℂ)⁻¹*
      (wconv (linkW ν u) (linkW ν u) (x-y)*Real.cos (u*(bareFrequency ν (0,x)-bareFrequency ν (0,y)))-
        wconv (linkW ν u) (linkW ν u) (x+y)*Real.cos (u*(bareFrequency ν (0,x)+bareFrequency ν (0,y))))) := by
  have ev : zeroK p u (x,y)=ContinuousMap.evalCLM ℂ (x,y) (zeroK p u) := rfl
  rw [ev]
  unfold zeroK
  simp only [map_smul,map_sum,map_add,map_sub,ContinuousMap.evalCLM_apply,smul_eq_mul]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,zeroAtom_sum]
  have Ln (w : SlabWave) : wconv (linkW ν u) (linkW ν u) (-w)=wconv (linkW ν u) (linkW ν u) w :=
    wconv_even (linkW_neg ν u) (linkW_neg ν u) w
  have e1 : wconv (linkW ν u) (linkW ν u) (-x+y)=wconv (linkW ν u) (linkW ν u) (x-y) := by
    rw [show -x+y=-(x-y) by abel,Ln]
  have e2 : wconv (linkW ν u) (linkW ν u) (-x+-y)=wconv (linkW ν u) (linkW ν u) (x+y) := by
    rw [show -x+-y=-(x+y) by abel,Ln]
  have e3 : wconv (linkW ν u) (linkW ν u) (-x-y)=wconv (linkW ν u) (linkW ν u) (x+y) := by
    rw [show -x-y=-(x+y) by abel,Ln]
  simp only [wrefl,if_true,Bool.false_eq_true,if_false,← sub_eq_add_neg,e1,e3,Fintype.sum_bool,
    Bool.not_true,Bool.not_false,testedC_apply,legPhase_true,legPhase_false]
  rw [show u*(bareFrequency ν (0,x)-bareFrequency ν (0,y))=u*bareFrequency ν (0,x)-u*bareFrequency ν (0,y)
      by ring,
    show u*(bareFrequency ν (0,x)+bareFrequency ν (0,y))=u*bareFrequency ν (0,x)+u*bareFrequency ν (0,y)
      by ring,Real.cos_sub,Real.cos_add]
  push_cast
  set cx := Complex.cos (↑u*↑(bareFrequency ν (0,x)))
  set sx := Complex.sin (↑u*↑(bareFrequency ν (0,x)))
  set cy := Complex.cos (↑u*↑(bareFrequency ν (0,y)))
  set sy := Complex.sin (↑u*↑(bareFrequency ν (0,y)))
  set Cm := wconv (linkW ν u) (linkW ν u) (x-y)
  set Cp := wconv (linkW ν u) (linkW ν u) (x+y)
  linear_combination (9*sx*sy*(Cm+Cp)*(bareFrequency ν (0,x):ℂ)⁻¹*(bareFrequency ν (0,y):ℂ)⁻¹)*Complex.I_sq

/-! ## Riemann sums over the slab grid -/

/-- **Uniform cell oscillation with a compact parameter set.** -/
theorem param_modulus {P : Type*} [MetricSpace P] {K : Set P} (hK : IsCompact K)
    {Φ : P × SlabWave → ℂ} (hΦ : Continuous Φ) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],cellMesh N₁ N₂ N₃<h₀ →
      ∀ a ∈ K,∀ z,‖Φ (a,z)-Φ (a,cellPoint3 (cellIdx3 N₁ N₂ N₃ z))‖ ≤ ε := by
  have u := (hK.prod isCompact_univ).uniformContinuousOn_of_continuous
    (s:=K ×ˢ (univ : Set SlabWave)) hΦ.continuousOn
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.1 u ε hε
  refine ⟨δ,δ0,fun N₁ N₂ N₃ _ _ _ mesh a ha z => ?_⟩
  have d : dist (a,z) (a,cellPoint3 (cellIdx3 N₁ N₂ N₃ z))<δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact (dist_cellIdx3_le z).trans_lt mesh
  rw [← dist_eq_norm]
  exact (hδ _ ⟨ha,mem_univ _⟩ _ ⟨ha,mem_univ _⟩ d).le

/-- **A grid average of a continuous function is its integral up to the cell oscillation.** -/
theorem riemann_cell {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃] {F : SlabWave → ℂ}
    (hF : Continuous F) {ε : ℝ} (h : ∀ z,‖F z-F (cellPoint3 (cellIdx3 N₁ N₂ N₃ z))‖ ≤ ε) :
    ‖((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹*∑ j : CellGrid N₁ N₂ N₃,F (cellPoint3 j)-∫ z,F z ∂waveLaw‖ ≤ ε := by
  rw [← integral_step (fun j => F (cellPoint3 j)),← integral_sub
    (cell_integrable (cellIdx3_measurable _ _ _) (fun j => F (cellPoint3 j)))
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have := norm_integral_le_of_norm_le_const (μ:=waveLaw) (C:=ε)
    (f:=fun z => F (cellPoint3 (cellIdx3 N₁ N₂ N₃ z))-F z) (Eventually.of_forall fun z => by
      rw [norm_sub_rev]; exact h z)
  simpa [probReal_univ] using this

theorem vol_eq (n M : ℕ) : slabVolume n M=(((n+1)*M*M:ℕ):ℝ) := by
  simp [slabVolume,area]; ring

theorem mesh_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => cellMesh (n+1) (m n) (m n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have b : Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have c (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) : Tendsto (fun n => 2*π/f n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have := ((c _ a).add (c _ b)).add (c _ b)
  simp only [add_zero] at this
  exact this

/-- The integrand of a self-convolution of a jointly continuous family. -/
theorem conv_integrand_cont {L : ℝ → SlabWave → ℂ} (hL : Continuous (fun q : ℝ × SlabWave => L q.1 q.2)) :
    Continuous (fun x : (ℝ × SlabWave) × SlabWave => L x.1.1 x.2*L x.1.1 (x.1.2-x.2)) := by
  have a : Continuous (fun x : (ℝ × SlabWave) × SlabWave => (x.1.1,x.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have b : Continuous (fun x : (ℝ × SlabWave) × SlabWave => (x.1.1,x.1.2-x.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)
  have A : Continuous (fun x : (ℝ × SlabWave) × SlabWave => L x.1.1 x.2) := hL.comp a
  have B : Continuous (fun x : (ℝ × SlabWave) × SlabWave => L x.1.1 (x.1.2-x.2)) := hL.comp b
  exact A.mul B

theorem linkW_joint (p : 0<ν) : Continuous (fun q : ℝ × SlabWave => linkW ν q.1 q.2) := by
  have a : Continuous (fun q : ℝ × SlabWave => bareFrequency ν (0,q.2)) :=
    (EulerSum.omega_cont205 ν).comp continuous_snd
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_fst.mul a))).div
    ((Complex.continuous_ofReal.comp a).pow 2) (fun x =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,x.2)).ne'))

theorem link_wpt (p : 0<ν) (t : ℝ) {n M : ℕ} [NeZero M] (k : SlabGrid n M) :
    EulerSum.link205 ν t (gridPoint 0 k)=linkW ν t (EulerSum.wpt k) :=
  EulerSum.link_cos205 p t (EulerSum.wpt k)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- **The symbol of `Z⊙Z` samples the continuum self-convolution of the link**, uniformly in
the time window and the grid momentum. -/
theorem sqSym_sample (p : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ q : SlabGrid n (m n),
      ‖EulerSum.sqSym ν t q-wconv (linkW ν t) (linkW ν t) (EulerSum.wpt q)‖ ≤ r := by
  have hΦ := conv_integrand_cont (linkW_joint p)
  have K : IsCompact (Icc (0:ℝ) T ×ˢ (univ : Set SlabWave)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨h₀,h₀0,H₀⟩ := param_modulus K hΦ hr
  have ev : ∀ᶠ n in atTop,cellMesh (n+1) (m n) (m n)<h₀ := (mesh_tendsto hm).eventually (gt_mem_nhds h₀0)
  filter_upwards [ev] with n mesh t ht q
  have h := H₀ (n+1) (m n) (m n) mesh (t,EulerSum.wpt q) ⟨ht,mem_univ _⟩
  have c : Continuous (fun z : SlabWave => (((t,EulerSum.wpt q) : ℝ × SlabWave),z)) :=
    (continuous_const (y:=((t,EulerSum.wpt q) : ℝ × SlabWave))).prodMk continuous_id
  have hF0 := hΦ.comp c
  have hF : Continuous (fun z => linkW ν t z*linkW ν t (EulerSum.wpt q-z)) := hF0
  have R := riemann_cell (N₁:=n+1) (N₂:=m n) (N₃:=m n) hF h
  rw [EulerSum.sqSym_conv,vol_eq]
  simp only [link_wpt p,EulerSum.wpt_sub]
  exact R

/-- **The grid multiplier samples `6ĥ_t cos(tΩ)`.** -/
theorem gMul_sample (p : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ k : SlabGrid n (m n),
      ‖EulerSum.gMul ν t k-oscC p t (EulerSum.wpt k)‖ ≤ 6*r := by
  filter_upwards [EulerSum.sample205 p hm T hr] with n h t ht k
  rw [oscC_apply,EulerSum.gMul,EulerSum.oscillation208]
  have e : (6:ℂ)*EulerSum.gridCube205 ν t k*(Real.cos (t*EulerSum.gridFreq ν k):ℂ)-
      6*((Real.cos (t*bareFrequency ν (0,EulerSum.wpt k)):ℂ)*EulerSum.h205 ν t (EulerSum.wpt k))=
      6*(Real.cos (t*EulerSum.gridFreq ν k):ℂ)*(EulerSum.gridCube205 ν t k-EulerSum.h205 ν t (EulerSum.wpt k)) := by
    rw [EulerSum.gridFreq_wpt]; ring
  rw [e,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  have c := Real.abs_cos_le_one (t*EulerSum.gridFreq ν k)
  have := h t ht k
  calc 6*|Real.cos (t*EulerSum.gridFreq ν k)| * ‖EulerSum.gridCube205 ν t k-EulerSum.h205 ν t (EulerSum.wpt k)‖
      ≤ 6*1*r := by gcongr
    _ = 6*r := by ring

theorem inv_freq_le (p : 0<ν) {n M : ℕ} [NeZero M] (k : SlabGrid n M) :
    ‖(EulerSum.gridFreq ν k:ℂ)⁻¹‖ ≤ ν⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (EulerSum.gridFreq_pos p k)]
  exact inv_anti₀ p (EulerSum.gridFreq_ge p k)

/-- **The grid kernel samples the continuum cross kernel at total momentum zero.** -/
theorem gKer_sample (p : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ k k' : SlabGrid n (m n),
      ‖EulerSum.gKer ν t k k'-zeroK p t (EulerSum.wpt k,EulerSum.wpt k')‖ ≤ 18*ν⁻¹^2*r := by
  filter_upwards [sqSym_sample p hm T hr] with n h t ht k k'
  rw [zeroK_eq,EulerSum.gKer]
  have a := h t ht (k-k')
  have b := h t ht (k+k')
  rw [EulerSum.wpt_sub] at a
  rw [EulerSum.wpt_add] at b
  set A := EulerSum.sqSym ν t (k-k')-wconv (linkW ν t) (linkW ν t) (EulerSum.wpt k-EulerSum.wpt k')
  set B := EulerSum.sqSym ν t (k+k')-wconv (linkW ν t) (linkW ν t) (EulerSum.wpt k+EulerSum.wpt k')
  have e : -9*((EulerSum.gridFreq ν k:ℂ)⁻¹*(EulerSum.gridFreq ν k':ℂ)⁻¹*
      (EulerSum.sqSym ν t (k-k')*Real.cos (t*(EulerSum.gridFreq ν k-EulerSum.gridFreq ν k'))-
        EulerSum.sqSym ν t (k+k')*Real.cos (t*(EulerSum.gridFreq ν k+EulerSum.gridFreq ν k'))))-
      -9*((bareFrequency ν (0,EulerSum.wpt k):ℂ)⁻¹*(bareFrequency ν (0,EulerSum.wpt k'):ℂ)⁻¹*
      (wconv (linkW ν t) (linkW ν t) (EulerSum.wpt k-EulerSum.wpt k')*
        Real.cos (t*(bareFrequency ν (0,EulerSum.wpt k)-bareFrequency ν (0,EulerSum.wpt k')))-
        wconv (linkW ν t) (linkW ν t) (EulerSum.wpt k+EulerSum.wpt k')*
          Real.cos (t*(bareFrequency ν (0,EulerSum.wpt k)+bareFrequency ν (0,EulerSum.wpt k')))))=
      -9*((EulerSum.gridFreq ν k:ℂ)⁻¹*(EulerSum.gridFreq ν k':ℂ)⁻¹*
        (A*Real.cos (t*(EulerSum.gridFreq ν k-EulerSum.gridFreq ν k'))-
          B*Real.cos (t*(EulerSum.gridFreq ν k+EulerSum.gridFreq ν k')))) := by
    simp only [A,B,EulerSum.gridFreq_wpt]; ring
  rw [e]
  have c1 := Real.abs_cos_le_one (t*(EulerSum.gridFreq ν k-EulerSum.gridFreq ν k'))
  have c2 := Real.abs_cos_le_one (t*(EulerSum.gridFreq ν k+EulerSum.gridFreq ν k'))
  have w1 := inv_freq_le p k
  have w2 := inv_freq_le p k'
  have hν : 0 ≤ ν⁻¹ := inv_nonneg.mpr p.le
  calc _ ≤ 9*(ν⁻¹*ν⁻¹*(r*1+r*1)) := by
        rw [norm_mul,norm_neg,Complex.norm_ofNat,norm_mul,norm_mul]
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr
        · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr
    _ = 18*ν⁻¹^2*r := by ring

/-! ## Continuity in time of the grid symbols -/

section
variable {n M : ℕ} [NeZero M]

theorem link_t_cont (p : 0<ν) (k : SlabGrid n M) :
    Continuous (fun t => EulerSum.link205 ν t (gridPoint 0 k)) := by
  simp_rw [link_wpt p]
  have h0 := (linkW_joint p).comp (continuous_id.prodMk (continuous_const (y:=EulerSum.wpt k)))
  exact h0

theorem line_t_cont (p : 0<ν) (z : Site n M) :
    Continuous (fun t => bareGridLine 0 (EulerSum.link205 ν t) z) := by
  unfold bareGridLine
  exact (continuous_finset_sum _ fun k _ => continuous_const.mul (link_t_cont p k)).div_const _

theorem gMul_t_cont (p : 0<ν) (k : SlabGrid n M) : Continuous (fun t => EulerSum.gMul ν t k) := by
  unfold EulerSum.gMul EulerSum.gridCube205
  exact (continuous_const.mul (continuous_finset_sum _ fun z _ => continuous_const.mul
    ((line_t_cont p z).pow 3))).mul
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const)))

theorem sqSym_t_cont (p : 0<ν) (q : SlabGrid n M) : Continuous (fun t => EulerSum.sqSym ν t q) := by
  unfold EulerSum.sqSym
  exact continuous_finset_sum _ fun z _ => continuous_const.mul ((line_t_cont p z).pow 2)

theorem gKer_t_cont (p : 0<ν) (k k' : SlabGrid n M) : Continuous (fun t => EulerSum.gKer ν t k k') := by
  unfold EulerSum.gKer
  have c (a : ℝ) : Continuous (fun t : ℝ => (Real.cos (t*a):ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  exact continuous_const.mul (continuous_const.mul
    (((sqSym_t_cont p _).mul (c _)).sub ((sqSym_t_cont p _).mul (c _))))
end

/-! ## Perturbed grid sums -/

section
variable {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]

theorem ginv_norm : ‖((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹‖=(((N₁*N₂*N₃:ℕ):ℝ))⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G_pos]

theorem mul_diff_le (g f δ : CellGrid N₁ N₂ N₃ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hδ : ∀ k,‖δ k‖ ≤ B) :
    ‖((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹*∑ k,conj (g k)*(δ k*f k)‖ ≤ B*(‖cellLp g‖*‖cellLp f‖) := by
  have g0 := G_pos (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
  calc _ ≤ (((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k,‖g k‖*(B*‖f k‖) := by
        rw [norm_mul,ginv_norm]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          (by positivity)
        rw [norm_mul,norm_mul,Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hδ k) (norm_nonneg _)) (norm_nonneg _)
    _ = B*((((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k,‖g k‖*‖f k‖) := by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid_l1l1_le g f) hB

theorem ker_diff_le (g f : CellGrid N₁ N₂ N₃ → ℂ) (δ : CellGrid N₁ N₂ N₃ → CellGrid N₁ N₂ N₃ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hδ : ∀ k k',‖δ k k'‖ ≤ B) :
    ‖((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹*∑ k,conj (g k)*(((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹*∑ k',δ k k'*f k')‖ ≤
      B*(‖cellLp g‖*‖cellLp f‖) := by
  have g0 := G_pos (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
  set Af := (((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k',‖f k'‖
  have Af0 : 0 ≤ Af := by positivity
  have inner (k : CellGrid N₁ N₂ N₃) :
      ‖((((N₁*N₂*N₃:ℕ):ℝ)):ℂ)⁻¹*∑ k',δ k k'*f k'‖ ≤ B*Af := by
    rw [norm_mul,ginv_norm]
    calc _ ≤ (((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k',B*‖f k'‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_))
            (by positivity)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hδ k k') (norm_nonneg _)
      _ = B*Af := by rw [← Finset.mul_sum]; ring
  calc _ ≤ (((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k,‖g k‖*(B*Af) := by
        rw [norm_mul,ginv_norm]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          (by positivity)
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (inner k) (norm_nonneg _)
    _ = B*(((((N₁*N₂*N₃:ℕ):ℝ))⁻¹*∑ k,‖g k‖)*Af) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (grid_l1_le g) (grid_l1_le f) Af0 (norm_nonneg _)) hB
end

/-! ## The zero fibre integrated up to `T` -/

theorem zeroGridForm_interval (p : 0<ν) {n M : ℕ} [NeZero M] (T : ℝ) (g f : SlabGrid n M → ℂ) :
    ∫ t in (0:ℝ)..T,EulerSum.zeroGridForm ν t g f=
      (slabVolume n M:ℂ)⁻¹*∑ k,conj (g k)*((∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)*f k)+
      (slabVolume n M:ℂ)⁻¹*∑ k,conj (g k)*((slabVolume n M:ℂ)⁻¹*
        ∑ k',(∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')*f k') := by
  have iM (k : SlabGrid n M) : IntervalIntegrable (fun t => EulerSum.gMul ν t k) volume 0 T :=
    (gMul_t_cont p k).intervalIntegrable 0 T
  have iK (k k' : SlabGrid n M) : IntervalIntegrable (fun t => EulerSum.gKer ν t k k') volume 0 T :=
    (gKer_t_cont p k k').intervalIntegrable 0 T
  unfold EulerSum.zeroGridForm
  have i1 : IntervalIntegrable (fun t => (slabVolume n M:ℂ)⁻¹*∑ k,conj (g k)*(EulerSum.gMul ν t k*f k))
      volume 0 T :=
    ((continuous_finset_sum _ fun k _ => continuous_const.mul ((gMul_t_cont p k).mul continuous_const)).const_mul
      _).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun t => (slabVolume n M:ℂ)⁻¹*∑ k,conj (g k)*((slabVolume n M:ℂ)⁻¹*
      ∑ k',EulerSum.gKer ν t k k'*f k')) volume 0 T :=
    ((continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun k' _ => (gKer_t_cont p k k').mul continuous_const))).const_mul
      _).intervalIntegrable 0 T
  have i3 (k : SlabGrid n M) : IntervalIntegrable (fun t => conj (g k)*((slabVolume n M:ℂ)⁻¹*
      ∑ k',EulerSum.gKer ν t k k'*f k')) volume 0 T :=
    (continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun k' _ => (gKer_t_cont p k k').mul continuous_const))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add i1 i2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum fun k _ => ((iM k).mul_const _).const_mul _,
    intervalIntegral.integral_finset_sum fun k _ => i3 k]
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun k' _ => (iK k k').mul_const _]
    simp_rw [intervalIntegral.integral_mul_const]

/-- **At total momentum zero the grid return integrated up to `T` is, against step functions, the
continuum return integrated up to `T`**, uniformly in the fibre functions, for all large slabs. -/
theorem zero_fibre_compare (p : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) (hT : 0 ≤ T) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ g f : SlabGrid n (m n) → ℂ,
      ‖(∫ t in (0:ℝ)..T,EulerSum.zeroGridForm ν t g f)-
        ⟪cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g,
          (∫ t in (0:ℝ)..T,zeroReturn p t) (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f)⟫_ℂ‖ ≤
        ε*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖) := by
  obtain ⟨h₀,h₀0,H₀⟩ := zeroInt_riemann p T (half_pos hε)
  set C : ℝ := (6+18*ν⁻¹^2)*(T+1)
  have C0 : 0<C := by positivity
  set r : ℝ := ε/2/C
  have r0 : 0<r := by positivity
  have ev : ∀ᶠ n in atTop,cellMesh (n+1) (m n) (m n)<h₀ := (mesh_tendsto hm).eventually (gt_mem_nhds h₀0)
  filter_upwards [ev,gMul_sample p hm T r0,gKer_sample p hm T r0] with n mesh hM hK g f
  have A := H₀ (n+1) (m n) (m n) mesh g f
  have dM (k : SlabGrid n (m n)) :
      ‖(∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)-mInt p T (EulerSum.wpt k)‖ ≤ 6*r*T := by
    have oc : Continuous (fun t => oscC p t (EulerSum.wpt k)) :=
      (continuous_eval_const (EulerSum.wpt k)).comp (oscC p).continuous
    rw [mInt_apply,← intervalIntegral.integral_sub ((gMul_t_cont p k).intervalIntegrable 0 T)
      (oc.intervalIntegrable 0 T)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=6*r)
      (f:=fun t => EulerSum.gMul ν t k-oscC p t (EulerSum.wpt k)) fun t ht => by
        rw [uIoc_of_le hT] at ht
        exact hM t ⟨ht.1.le,ht.2⟩ k
    rwa [sub_zero,abs_of_nonneg hT] at this
  have dK (k k' : SlabGrid n (m n)) :
      ‖(∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')-kInt p T (EulerSum.wpt k,EulerSum.wpt k')‖ ≤
        18*ν⁻¹^2*r*T := by
    have kc : Continuous (fun t => zeroK p t (EulerSum.wpt k,EulerSum.wpt k')) :=
      (continuous_eval_const (EulerSum.wpt k,EulerSum.wpt k')).comp (zeroK_cont p)
    rw [kInt_apply,← intervalIntegral.integral_sub ((gKer_t_cont p k k').intervalIntegrable 0 T)
      (kc.intervalIntegrable 0 T)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=18*ν⁻¹^2*r)
      (f:=fun t => EulerSum.gKer ν t k k'-zeroK p t (EulerSum.wpt k,EulerSum.wpt k')) fun t ht => by
        rw [uIoc_of_le hT] at ht
        exact hK t ⟨ht.1.le,ht.2⟩ k k'
    rwa [sub_zero,abs_of_nonneg hT] at this
  have B1 := mul_diff_le (N₁:=n+1) (N₂:=m n) (N₃:=m n) g f
    (fun k => (∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)-mInt p T (EulerSum.wpt k)) (by positivity) dM
  have B2 := ker_diff_le (N₁:=n+1) (N₂:=m n) (N₃:=m n) g f
    (fun k k' => (∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')-kInt p T (EulerSum.wpt k,EulerSum.wpt k'))
    (by positivity) dK
  have wp (k : SlabGrid n (m n)) : cellPoint3 k=EulerSum.wpt k := rfl
  rw [zeroGridForm_interval p,vol_eq]
  set G : ℂ := ((((n+1)*m n*m n:ℕ):ℝ):ℂ)
  set Rm := G⁻¹*∑ j : SlabGrid n (m n),conj (g j)*(mInt p T (cellPoint3 j)*f j)
  set Rk := G⁻¹*∑ j : SlabGrid n (m n),conj (g j)*(G⁻¹*∑ j',kInt p T (cellPoint3 j,cellPoint3 j')*f j')
  have e1 : G⁻¹*∑ k,conj (g k)*((∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)*f k)-Rm=
      G⁻¹*∑ k,conj (g k)*(((∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)-mInt p T (EulerSum.wpt k))*f k) := by
    simp only [Rm,← mul_sub,← Finset.sum_sub_distrib,wp]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
  have e2 : G⁻¹*∑ k,conj (g k)*(G⁻¹*∑ k',(∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')*f k')-Rk=
      G⁻¹*∑ k,conj (g k)*(G⁻¹*∑ k',((∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')-
        kInt p T (EulerSum.wpt k,EulerSum.wpt k'))*f k') := by
    simp only [Rk,Finset.mul_sum,← Finset.sum_sub_distrib,wp]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have hC : (6*r*T+18*ν⁻¹^2*r*T) ≤ ε/2 := by
    have : (6+18*ν⁻¹^2)*T*r ≤ (6+18*ν⁻¹^2)*(T+1)*r := by gcongr; linarith
    have e : (6+18*ν⁻¹^2)*(T+1)*r=ε/2 := by simp only [r,C]; field_simp
    nlinarith
  calc _ = ‖(G⁻¹*∑ k,conj (g k)*((∫ t in (0:ℝ)..T,EulerSum.gMul ν t k)*f k)-Rm)+
          (G⁻¹*∑ k,conj (g k)*(G⁻¹*∑ k',(∫ t in (0:ℝ)..T,EulerSum.gKer ν t k k')*f k')-Rk)-
          (⟪cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g,(∫ t in (0:ℝ)..T,zeroReturn p t)
            (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f)⟫_ℂ-(Rm+Rk))‖ := by ring_nf
    _ ≤ (6*r*T)*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)+
        (18*ν⁻¹^2*r*T)*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)+
        ε/2*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖) := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) A)
          · rw [e1]; exact B1
          · rw [e2]; exact B2
    _ ≤ (ε/2)*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)+
        ε/2*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖) := by
          rw [← add_mul]; gcongr
    _ = _ := by ring
