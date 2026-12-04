import SlabHeat3D.WeakWindow
/-! The original evolved heat source as a function of the initial phase point. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

def propagatedSource (ν g ε d : ℝ) (t : ℝ) (x : Phase n M) :=
  ∫ w,sigma (microPath ν g ε d (x,w) t).2 ∂bathLaw M

private theorem source_measurable_at (d t : ℝ) :
    Measurable (fun z : PreparedSample n M => sigma (microPath ν g ε d z t).2) :=
  sigma_phase_continuous.measurable.comp (((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted t.toNNReal).mono
    ((bathFiltration n M).le _) le_rfl)

/-- With the same actual bath realization, initial states have a Gronwall
distance bound governed by the square roots of their true path energies. -/
theorem physical_initial_stability (T : ℝ≥0) (d : ℝ) (w : BathSample M) (x y : Phase n M) {U : ℝ}
    (hU : 0≤U) (hx : ∀ r ∈ Icc (0:ℝ) T, Real.sqrt (energy ν g ε (microPath ν g ε d (x,w) r))≤U)
    (hy : ∀ r ∈ Icc (0:ℝ) T, Real.sqrt (energy ν g ε (microPath ν g ε d (y,w) r))≤U) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
    dist (microPath ν g ε d (x,w) t) (microPath ν g ε d (y,w) t) ≤ dist x y *
      Real.exp ((1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U)*t) := by
  let K : ℝ≥0 := ⟨1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U,by positivity⟩
  have hk : 0<(K:ℝ) := by change 0<1+_+_; positivity
  have he := record_stability_on_paths hk (smooth_slabDrift ν g ε).continuous (actualDrive_continuous d (x,w))
    (actualDrive_continuous d (y,w)) (preparedState_record hν hg hε d T (x,w)) (preparedState_record hν hg hε d T (y,w))
    (D:=0) (fun r _ => by change ‖actualDrive d (x,w) r-actualDrive d (x,w) 0-(actualDrive d (x,w) r-actualDrive d (x,w) 0)‖≤0; simp)
    (fun r hr => (slabDrift_secant_le ν hg hε hU _ _ (hx r hr) (hy r hr)).trans
      (mul_le_mul_of_nonneg_right (by change _≤1+_+_; linarith) dist_nonneg)) ht
  simpa only [add_zero] using he

/-- Conditional on every deterministic initial state, the endpoint source is
integrable and has a polynomial growth bound independent of time within T. -/
theorem conditional_source_bound (hn : 0<n) (T : ℝ≥0) :
    ∃ C : ℝ, 0≤C ∧ ∀ (x : Phase n M) d, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun w => sigma (microPath ν g ε d (x,w) t).2) (bathLaw M) ∧
      |propagatedSource ν g ε d t x| ≤ C*(1+energy ν g ε x) := by
  obtain ⟨A,hA,V,hm,hV,hi,h⟩ := physical_conditional_energy (n:=n) (M:=M) hν hg hε T (p:=2) (by norm_num)
  have hi2 : Integrable (fun w => V w^2) (bathLaw M) := by
    apply hi.mono' (hm.pow_const 2).aestronglyMeasurable; apply ae_of_all; intro w
    rw [Real.norm_of_nonneg (sq_nonneg _),two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (hV w) (by linarith [Real.add_one_le_exp (V w)] : V w≤Real.exp (V w)) 2
  let J := ∫ w,V w^2 ∂bathLaw M
  have hJ : 0≤J := integral_nonneg fun w => sq_nonneg _
  refine ⟨2*A^2+2*J,by positivity,?_⟩
  intro x d hd t ht
  let H := energy ν g ε x
  have hH : 0≤H := (abs_nonneg (sigma x.2)).trans (physical_sigma_energy_le hn ν hg hε x)
  let B := fun w => 2*A^2*H + 2*V w^2
  have hB : Integrable B (bathLaw M) := (integrable_const _).add (hi2.const_mul 2)
  have hb (w) : ‖sigma (microPath ν g ε d (x,w) t).2‖≤ B w := by
    have he := physical_sigma_energy_le hn ν hg hε (microPath ν g ε d (x,w) t)
    have hv := (Real.sqrt_le_iff.mp (h x w d hd t ht)).2
    change _≤(A*Real.sqrt H+V w)^2 at hv
    change |sigma _|≤2*A^2*H+2*V w^2
    nlinarith only [he,hv,sq_nonneg (A*Real.sqrt H-V w),congrArg (fun r => A^2*r) (Real.sq_sqrt hH)]
  have hs : Integrable (fun w => sigma (microPath ν g ε d (x,w) t).2) (bathLaw M) :=
    hB.mono' ((source_measurable_at hν hg hε d t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hs,(norm_integral_le_of_norm_le hB (ae_of_all _ hb)).trans ?_⟩
  change (∫ w,2*A^2*H+2*V w^2 ∂bathLaw M)≤(2*A^2+2*J)*(1+H)
  rw [integral_add (integrable_const _) (hi2.const_mul 2),integral_const,probReal_univ,one_smul,integral_const_mul]
  change _+2*J≤_; nlinarith only [sq_nonneg A,mul_nonneg hJ hH]

/-- A single integrable bath random variable controls the response to every
pair of deterministic initial states, at every physical bias and time in T. -/
theorem conditional_source_initial_lipschitz (T : ℝ≥0) :
    ∃ C k : ℝ, 0≤C ∧ 0≤k ∧ ∃ W : BathSample M → ℝ, Integrable W (bathLaw M) ∧ (∀ w,0≤W w) ∧
      ∀ (x y : Phase n M) w d, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
        |sigma (microPath ν g ε d (x,w) t).2-sigma (microPath ν g ε d (y,w) t).2| ≤
          C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y*W w := by
  let K := 1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖
  let b := 6*Real.sqrt ε
  let p := 1+b*(T:ℝ)
  have hb : 0≤b := by dsimp [b]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  obtain ⟨A,hA,V,_,hV,hi,h⟩ := physical_conditional_energy (n:=n) (M:=M) hν hg hε T hp
  refine ⟨4*area M*Real.exp (K*T),p*A,by unfold area; positivity,mul_nonneg hp.le hA,
    fun w => Real.exp (p*V w),hi,fun w => (Real.exp_pos _).le,?_⟩
  intro x y w d hd t ht
  let E := fun z : Phase n M => Real.sqrt (energy ν g ε z)
  let U := A*(E x+E y)+V w
  have hU : 0≤U := by dsimp [U,E]; positivity [hV w]
  have hx (s) (hs : s ∈ Icc 0 (T:ℝ)) := (h x w d hd s hs).trans
    (show A*E x+V w≤U by dsimp [U]; nlinarith only [mul_nonneg hA (Real.sqrt_nonneg (energy ν g ε y))])
  have hy (s) (hs : s ∈ Icc 0 (T:ℝ)) := (h y w d hd s hs).trans
    (show A*E y+V w≤U by dsimp [U]; nlinarith only [mul_nonneg hA (Real.sqrt_nonneg (energy ν g ε x))])
  have hxy := physical_initial_stability hν hg hε T d w x y hU hx hy ht
  have hs := sigma_difference ν hg hε hU _ _ (hx t ht) (hy t ht)
  have he : U*Real.exp ((K+b*U)*t) ≤ Real.exp (K*T)*Real.exp (p*A*(E x+E y))*Real.exp (p*V w) := by
    apply (mul_le_mul (by linarith [Real.add_one_le_exp U] : U≤Real.exp U)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by dsimp [K]; positivity : 0≤K+b*U))) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    simp only [←Real.exp_add]; congr 1; dsimp only [p,U]; ring
  have ha : 0≤4*area M := by unfold area; positivity
  apply hs.trans ((mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hU)).trans ?_)
  calc
    _ = (4*area M*dist x y)*(U*Real.exp ((K+b*U)*t)) := by dsimp only [K,b]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left he (mul_nonneg ha (dist_nonneg (x:=x) (y:=y))) using 1; ring

/-- Actual later-time test in Gibbs L². Its Lipschitz bound allows the
initial state to vary and it is uniform in the subsequent time and bias. -/
theorem propagated_source_control (hn : 0<n) (T : ℝ≥0) :
    ∃ C k : ℝ, 0≤C ∧ 0≤k ∧ ∀ d : ℝ, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
      MemLp (propagatedSource (n:=n) (M:=M) ν g ε d t) 2 (gibbs n M ν g ε) ∧
      ∀ x y : Phase n M, |propagatedSource ν g ε d t x-propagatedSource ν g ε d t y| ≤
        C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y := by
  obtain ⟨C,k,hC,hk,W,hW,hW0,hxy⟩ := conditional_source_initial_lipschitz (n:=n) (M:=M) hν hg hε T
  obtain ⟨L,hL,hl⟩ := conditional_source_bound (M:=M) hν hg hε hn T
  let J := ∫ w,W w ∂bathLaw M
  have hJ : 0≤J := integral_nonneg hW0
  refine ⟨C*J,k,mul_nonneg hC hJ,hk,?_⟩
  intro d hd t ht
  have hm := (source_measurable_at (n:=n) (M:=M) hν hg hε d t).stronglyMeasurable.integral_prod_right' (ν:=bathLaw M)
  constructor
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    let H := energy (n:=n) (M:=M) ν g ε
    have hi := (gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)).const_mul ((4*L)^2)
    apply hi.mono' (hm.measurable.pow_const 2).aestronglyMeasurable
    apply ae_of_all; intro x
    have he : 1+H x≤4*Real.exp (H x/4) := by linarith [Real.add_one_le_exp (H x/4)]
    have hb := (hl x d hd t ht).2.trans (mul_le_mul_of_nonneg_left he hL)
    change ‖(propagatedSource ν g ε d t x)^2‖ ≤ (4*L)^2*Real.exp ((1/2)*H x)
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq
    rw [mul_pow,mul_pow,←Real.exp_nat_mul]; push_cast; rw [show 2*(H x/4)=(1/2)*H x by ring]; ring
  · intro x y
    let D := C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y
    unfold propagatedSource
    rw [← integral_sub (hl x d hd t ht).1 (hl y d hd t ht).1]
    apply (norm_integral_le_of_norm_le (f:=fun w => sigma (microPath ν g ε d (x,w) t).2-sigma (microPath ν g ε d (y,w) t).2) (hW.const_mul D) (ae_of_all _ (fun w => hxy x y w d hd t ht))).trans_eq
    rw [integral_const_mul]; dsimp only [J,D]; ring

/-- The genuine evolved surface test is already admissible for the L²
reservoir score. The separate drift comparison for this test remains. -/
theorem propagated_bathOnly_score (hn : 0<n) (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let f := propagatedSource (n:=n) (M:=M) ν g ε d u
    Tendsto (fun t => ((∫ z,f (bathOnlyState d z t) ∂preparedLaw n M ν g ε)-
      (∫ z,f (bathOnlyState 0 z t) ∂preparedLaw n M ν g ε))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(d*sigma x.2)*f x ∂gibbs n M ν g ε)) := by
  obtain ⟨_,_,_,_,ht⟩ := propagated_source_control (M:=M) hν hg hε hn u
  exact physical_bathOnly_weak_score hν hg hε hn hd (ht d hd u ⟨u.coe_nonneg,le_rfl⟩).1


end
end SlabHeat3D
