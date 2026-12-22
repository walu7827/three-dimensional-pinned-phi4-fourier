import SlabHeat3D.StepRiemann

/-! # M3, Lemma le:return-positive: the zero-momentum return against step functions

Paper (proof of Lemma le:return-positive): "Hence the cross part is a
Riemann sum of a continuous kernel, uniformly in `t` in compact sets."

The multiplier `6h_t cos(tΩ)` and the kernel of the cross part at total
momentum zero are jointly continuous in time and wave vectors. Against
step functions on a fine grid, the continuum return at each time
`t∈[0,T]`, and its integral over `[0,T]`, are their sampled grid sums up to
`ε` times the grid norms.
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

theorem testedC_joint (p : 0<ν) (s : Bool) : Continuous (fun q : ℝ × SlabWave => testedC p s false q.1 q.2) :=
  ContinuousMap.continuous_uncurry_of_continuous (testedC p s false)

theorem freeC_joint (p : 0<ν) (s : Bool) : Continuous (fun q : ℝ × SlabWave => freeC p s false q.1 q.2) :=
  ContinuousMap.continuous_uncurry_of_continuous (freeC p s false)

/-- Convolution of jointly continuous families is jointly continuous. -/
theorem conv_joint_gen (F G : ℝ → C(SlabWave,ℂ)) (hF : Continuous (fun q : ℝ × SlabWave => F q.1 q.2))
    (hG : Continuous (fun q : ℝ × SlabWave => G q.1 q.2)) :
    Continuous (fun q : ℝ × SlabWave => wconv (F q.1) (G q.1) q.2) := by
  have a : Continuous (fun x : (ℝ × SlabWave) × SlabWave => (x.1.1,x.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have b : Continuous (fun x : (ℝ × SlabWave) × SlabWave => (x.1.1,x.1.2-x.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)
  have F' : Continuous (fun x : (ℝ × SlabWave) × SlabWave => F x.1.1 x.2) := hF.comp a
  have G' : Continuous (fun x : (ℝ × SlabWave) × SlabWave => G x.1.1 (x.1.2-x.2)) := hG.comp b
  have hf : Continuous (Function.uncurry fun (q : ℝ × SlabWave) (z : SlabWave) => F q.1 z*G q.1 (q.2-z)) :=
    F'.mul G'
  have := continuous_parametric_integral_of_continuous (μ:=waveLaw) hf isCompact_univ
  rw [Measure.restrict_univ] at this
  exact this

theorem crossK_apply (rl rr : Bool) (α β Φ : C(SlabWave,ℂ)) (z : SlabWave × SlabWave) :
    crossK rl rr α β Φ z=α (wrefl rl z.1)*Φ (wrefl rl z.1+wrefl rr z.2)*β (wrefl rr z.2) := rfl

/-- Cross kernels of jointly continuous families are jointly continuous. -/
theorem crossK_joint (rl rr : Bool) (A B Φ : ℝ → C(SlabWave,ℂ))
    (hA : Continuous (fun q : ℝ × SlabWave => A q.1 q.2)) (hB : Continuous (fun q : ℝ × SlabWave => B q.1 q.2))
    (hΦ : Continuous (fun q : ℝ × SlabWave => Φ q.1 q.2)) :
    Continuous (fun q : ℝ × (SlabWave × SlabWave) => crossK rl rr (A q.1) (B q.1) (Φ q.1) q.2) := by
  simp only [crossK_apply]
  have x : Continuous (fun q : ℝ × (SlabWave × SlabWave) => (q.1,wrefl rl q.2.1)) :=
    continuous_fst.prodMk ((wrefl_cont rl).comp continuous_snd.fst)
  have y : Continuous (fun q : ℝ × (SlabWave × SlabWave) => (q.1,wrefl rr q.2.2)) :=
    continuous_fst.prodMk ((wrefl_cont rr).comp continuous_snd.snd)
  have xy : Continuous (fun q : ℝ × (SlabWave × SlabWave) => (q.1,wrefl rl q.2.1+wrefl rr q.2.2)) :=
    continuous_fst.prodMk (((wrefl_cont rl).comp continuous_snd.fst).add ((wrefl_cont rr).comp continuous_snd.snd))
  have A' : Continuous (fun q : ℝ × (SlabWave × SlabWave) => A q.1 (wrefl rl q.2.1)) := hA.comp x
  have B' : Continuous (fun q : ℝ × (SlabWave × SlabWave) => B q.1 (wrefl rr q.2.2)) := hB.comp y
  have Φ' : Continuous (fun q : ℝ × (SlabWave × SlabWave) => Φ q.1 (wrefl rl q.2.1+wrefl rr q.2.2)) := hΦ.comp xy
  exact (A'.mul Φ').mul B'

theorem conv_joint (p : 0<ν) (c d : Bool) :
    Continuous (fun q : ℝ × SlabWave => convC (freeC p c false q.1) (freeC p d false q.1) q.2) :=
  conv_joint_gen (freeC p c false) (freeC p d false) (freeC_joint p c) (freeC_joint p d)

theorem atomK_joint (p : 0<ν) (rl rr a b c d : Bool) :
    Continuous (fun q : ℝ × (SlabWave × SlabWave) => atomK p q.1 rl rr a b c d q.2) :=
  crossK_joint rl rr (testedC p a false) (testedC p b false) (fun u => convC (freeC p c false u) (freeC p d false u))
    (testedC_joint p a) (testedC_joint p b) (conv_joint p c d)

/-- Joint continuity gives continuity into continuous kernels. -/
theorem kernel_cont_of_joint {K : ℝ → KS} (hK : Continuous (fun q : ℝ × (SlabWave × SlabWave) => K q.1 q.2)) :
    Continuous K := by
  have := (ContinuousMap.curry ⟨fun q : ℝ × (SlabWave × SlabWave) => K q.1 q.2,hK⟩).continuous
  convert this using 1

theorem atomK_cont (p : 0<ν) (rl rr a b c d : Bool) : Continuous (fun u => atomK p u rl rr a b c d) :=
  kernel_cont_of_joint (atomK_joint p rl rr a b c d)

/-- **The cross kernel at total momentum zero depends continuously on time.** -/
theorem zeroK_cont (p : 0<ν) : Continuous (zeroK p) := by
  show Continuous (fun u => zeroK p u)
  unfold zeroK
  refine continuous_const.smul (continuous_finset_sum _ fun σ _ => continuous_finset_sum _ fun s₁ _ =>
    continuous_finset_sum _ fun s₂ _ => ?_)
  exact (((atomK_cont p _ _ _ _ _ _).sub (atomK_cont p _ _ _ _ _ _)).sub (atomK_cont p _ _ _ _ _ _)).add
    (atomK_cont p _ _ _ _ _ _)

variable {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
local notation "Cell" => CellGrid N₁ N₂ N₃
local notation "cell" => cellIdx3 N₁ N₂ N₃
local notation "G" => ((N₁*N₂*N₃:ℕ):ℝ)

/-- The mesh of the cell grid. -/
def cellMesh (N₁ N₂ N₃ : ℕ) : ℝ := 2*π/N₁+2*π/N₂+2*π/N₃

/-- **Uniform cell oscillation of a multiplier family on `[0,T]`.** -/
theorem mul_modulus {m : ℝ × SlabWave → ℂ} (hm : Continuous m) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],cellMesh N₁ N₂ N₃<h₀ →
      ∀ t ∈ Icc 0 T,∀ w,‖m (t,w)-m (t,cellPoint3 (cellIdx3 N₁ N₂ N₃ w))‖ ≤ ε := by
  have u := (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
    (s:=Icc 0 T ×ˢ (univ : Set SlabWave)) hm.continuousOn
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.1 u ε hε
  refine ⟨δ,δ0,fun N₁ N₂ N₃ _ _ _ mesh t ht w => ?_⟩
  have d : dist (t,w) (t,cellPoint3 (cellIdx3 N₁ N₂ N₃ w))<δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact (dist_cellIdx3_le w).trans_lt mesh
  rw [← dist_eq_norm]
  exact (hδ _ ⟨ht,mem_univ _⟩ _ ⟨ht,mem_univ _⟩ d).le

/-- **Uniform cell oscillation of a kernel family on `[0,T]`.** -/
theorem ker_modulus {k : ℝ × (SlabWave × SlabWave) → ℂ} (hk : Continuous k) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],cellMesh N₁ N₂ N₃<h₀ →
      ∀ t ∈ Icc 0 T,∀ x y,
        ‖k (t,(x,y))-k (t,(cellPoint3 (cellIdx3 N₁ N₂ N₃ x),cellPoint3 (cellIdx3 N₁ N₂ N₃ y)))‖ ≤ ε := by
  have u := (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
    (s:=Icc 0 T ×ˢ (univ : Set (SlabWave × SlabWave))) hk.continuousOn
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.1 u ε hε
  refine ⟨δ,δ0,fun N₁ N₂ N₃ _ _ _ mesh t ht x y => ?_⟩
  have d : dist (t,(x,y)) (t,(cellPoint3 (cellIdx3 N₁ N₂ N₃ x),cellPoint3 (cellIdx3 N₁ N₂ N₃ y)))<δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Prod.dist_eq]
    exact max_lt ((dist_cellIdx3_le x).trans_lt mesh) ((dist_cellIdx3_le y).trans_lt mesh)
  rw [← dist_eq_norm]
  exact (hδ _ ⟨ht,mem_univ _⟩ _ ⟨ht,mem_univ _⟩ d).le

/-! ## The return integrated over a finite time interval -/

theorem waveMul_add' (m m' : C(SlabWave,ℂ)) :
    waveMul (m+m').continuous=waveMul m.continuous+waveMul m'.continuous := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (waveMul m.continuous f) (waveMul m'.continuous f),waveMul_ae m.continuous f,
    waveMul_ae m'.continuous f,waveMul_ae (m+m').continuous f] with x e1 e2 e3 e4
  rw [ContinuousLinearMap.add_apply,e1,Pi.add_apply,e2,e3,e4,ContinuousMap.add_apply,add_mul]

theorem waveMul_smul' (c : ℂ) (m : C(SlabWave,ℂ)) :
    waveMul (c•m).continuous=c•waveMul m.continuous := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (waveMul m.continuous f),waveMul_ae m.continuous f,
    waveMul_ae (c•m).continuous f] with x e1 e2 e3
  rw [ContinuousLinearMap.smul_apply,e1,Pi.smul_apply,e2,e3,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc]

/-- Multiplication by a continuous function, as a bounded linear map. -/
def waveMulL : C(SlabWave,ℂ) →L[ℂ] H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun m => waveMul m.continuous
      map_add' := waveMul_add'
      map_smul' := waveMul_smul' }
    1 fun m => by
      rw [one_mul]
      exact waveMul_norm_le m.continuous (norm_nonneg _) (fun x => m.norm_coe_le_norm x)

theorem waveMulL_apply (m : C(SlabWave,ℂ)) : waveMulL m=waveMul m.continuous := rfl

/-- The multiplier integrated up to `T`. -/
def mInt (p : 0<ν) (T : ℝ) : C(SlabWave,ℂ) := ∫ t in (0:ℝ)..T,oscC p t

/-- The cross kernel integrated up to `T`. -/
def kInt (p : 0<ν) (T : ℝ) : KS := ∫ t in (0:ℝ)..T,zeroK p t

theorem mInt_apply (p : 0<ν) (T : ℝ) (x : SlabWave) : mInt p T x=∫ t in (0:ℝ)..T,oscC p t x := by
  unfold mInt
  exact ((ContinuousMap.evalCLM ℂ x).intervalIntegral_comp_comm
    ((oscC p).continuous.intervalIntegrable (μ:=volume) 0 T)).symm

theorem kInt_apply (p : 0<ν) (T : ℝ) (z : SlabWave × SlabWave) : kInt p T z=∫ t in (0:ℝ)..T,zeroK p t z := by
  unfold kInt
  exact ((ContinuousMap.evalCLM ℂ z).intervalIntegral_comp_comm
    ((zeroK_cont p).intervalIntegrable (μ:=volume) 0 T)).symm

/-- **The return at total momentum zero integrated up to `T` is a multiplication plus a
continuous-kernel operator.** -/
theorem zeroReturn_interval (p : 0<ν) (T : ℝ) :
    ∫ t in (0:ℝ)..T,zeroReturn p t=waveMul (mInt p T).continuous+kOp (kInt p T) := by
  have e : ∀ t,zeroReturn p t=waveMulL (oscC p t)+kOpL (zeroK p t) := fun t => by
    rw [zeroReturn,zeroCross_kOp,kOpL_apply]; rfl
  simp_rw [e]
  have i1 : IntervalIntegrable (fun t => waveMulL (oscC p t)) volume 0 T :=
    (waveMulL.continuous.comp (oscC p).continuous).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun t => kOpL (zeroK p t)) volume 0 T :=
    (kOpL.continuous.comp (zeroK_cont p)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add i1 i2,
    waveMulL.intervalIntegral_comp_comm ((oscC p).continuous.intervalIntegrable 0 T),
    kOpL.intervalIntegral_comp_comm ((zeroK_cont p).intervalIntegrable 0 T),kOpL_apply]
  rfl

/-- **The integrated return at total momentum zero against step functions is a Riemann sum of
a continuous multiplier and a continuous kernel.** -/
theorem zeroInt_riemann (p : 0<ν) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],cellMesh N₁ N₂ N₃<h₀ →
      ∀ g f : CellGrid N₁ N₂ N₃ → ℂ,
        ‖⟪cellLp g,(∫ t in (0:ℝ)..T,zeroReturn p t) (cellLp f)⟫_ℂ-
          (((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j,conj (g j)*(mInt p T (cellPoint3 j)*f j)+
            ((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j,conj (g j)*
              (((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j',kInt p T (cellPoint3 j,cellPoint3 j')*f j'))‖ ≤
          ε*(‖cellLp g‖*‖cellLp f‖) := by
  have e2 : 0<ε/2 := half_pos hε
  obtain ⟨h₁,h₁0,H₁⟩ := mul_modulus (m:=fun q : ℝ × SlabWave => mInt p T q.2)
    ((mInt p T).continuous.comp continuous_snd) 0 e2
  obtain ⟨h₂,h₂0,H₂⟩ := ker_modulus (k:=fun q : ℝ × (SlabWave × SlabWave) => kInt p T q.2)
    ((kInt p T).continuous.comp continuous_snd) 0 e2
  refine ⟨min h₁ h₂,lt_min h₁0 h₂0,fun N₁ N₂ N₃ _ _ _ mesh g f => ?_⟩
  have a := mul_riemann (mInt p T).continuous
    (H₁ N₁ N₂ N₃ (mesh.trans_le (min_le_left _ _)) 0 ⟨le_rfl,le_rfl⟩) g f
  have b := kernel_riemann (kInt p T)
    (H₂ N₁ N₂ N₃ (mesh.trans_le (min_le_right _ _)) 0 ⟨le_rfl,le_rfl⟩) g f
  rw [zeroReturn_interval,ContinuousLinearMap.add_apply,inner_add_right]
  calc _ = ‖(⟪cellLp g,waveMul (mInt p T).continuous (cellLp f)⟫_ℂ-
          ((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j,conj (g j)*(mInt p T (cellPoint3 j)*f j))+
        (⟪cellLp g,kOp (kInt p T) (cellLp f)⟫_ℂ-((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j,conj (g j)*
          (((N₁*N₂*N₃:ℕ):ℂ)⁻¹*∑ j',kInt p T (cellPoint3 j,cellPoint3 j')*f j'))‖ := by ring_nf
    _ ≤ ε/2*(‖cellLp g‖*‖cellLp f‖)+ε/2*(‖cellLp g‖*‖cellLp f‖) := (norm_add_le _ _).trans (add_le_add a b)
    _ = _ := by ring
