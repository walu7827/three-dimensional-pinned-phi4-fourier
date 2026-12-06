import SlabHeat3D.TerminalStorageBounds
/-! Conditional integrability and bath perturbation of the original evolved plane storage. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
variable (j : Fin n)
include hν hg hε

def propagatedStorage (ν g ε : ℝ) (j : Fin n) (d t : ℝ) (x : Phase n M) :=
  ∫ w,planeStorage ν g ε j (microPath ν g ε d (x,w) t) ∂bathLaw M

private theorem terminal_storage_measurable_at (d t : ℝ) :
    Measurable (fun z : PreparedSample n M => planeStorage ν g ε j (microPath ν g ε d z t)) :=
  (planeStorage_continuous ν g ε j).measurable.comp (((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted t.toNNReal).mono
    ((bathFiltration n M).le _) le_rfl)

/-- Conditional on every deterministic initial state, the endpoint storage is
integrable and has a polynomial growth bound independent of time within T. -/
theorem conditional_storage_bound (hn : 0<n) (T : ℝ≥0) :
    ∃ C : ℝ, 0≤C ∧ ∀ (x : Phase n M) d, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun w => planeStorage ν g ε j (microPath ν g ε d (x,w) t)) (bathLaw M) ∧
      |propagatedStorage ν g ε j d t x| ≤ C*(1+energy ν g ε x) := by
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
  have hb (w) : ‖planeStorage ν g ε j (microPath ν g ε d (x,w) t)‖≤ B w := by
    have he := planeStorage_energy_bound ν hg hε j (microPath ν g ε d (x,w) t)
    have hn0 := abs_nonneg (planeStorage ν g ε j (microPath ν g ε d (x,w) t))
    have hv := (Real.sqrt_le_iff.mp (h x w d hd t ht)).2
    change _≤(A*Real.sqrt H+V w)^2 at hv
    change |planeStorage _ _ _ _ _|≤2*A^2*H+2*V w^2
    nlinarith only [he,hn0,hv,sq_nonneg (A*Real.sqrt H-V w),congrArg (fun r => A^2*r) (Real.sq_sqrt hH)]
  have hs : Integrable (fun w => planeStorage ν g ε j (microPath ν g ε d (x,w) t)) (bathLaw M) :=
    hB.mono' ((terminal_storage_measurable_at hν hg hε j d t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hs,(norm_integral_le_of_norm_le hB (ae_of_all _ hb)).trans ?_⟩
  change (∫ w,2*A^2*H+2*V w^2 ∂bathLaw M)≤(2*A^2+2*J)*(1+H)
  rw [integral_add (integrable_const _) (hi2.const_mul 2),integral_const,probReal_univ,one_smul,integral_const_mul]
  change _+2*J≤_; nlinarith only [sq_nonneg A,mul_nonneg hJ hH]

/-- A single integrable bath random variable controls the response to every
pair of deterministic initial states, at every physical bias and time in T. -/
theorem conditional_storage_initial_lipschitz (T : ℝ≥0) :
    ∃ C k : ℝ, 0≤C ∧ 0≤k ∧ ∃ W : BathSample M → ℝ, Integrable W (bathLaw M) ∧ (∀ w,0≤W w) ∧
      ∀ (x y : Phase n M) w d, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
        |planeStorage ν g ε j (microPath ν g ε d (x,w) t)-planeStorage ν g ε j (microPath ν g ε d (y,w) t)| ≤
          C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y*W w := by
  let K := 1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖
  let b := 6*Real.sqrt ε
  obtain ⟨L,l,hL,hl,lip⟩ := planeStorage_energy_lipschitz (M:=M) hν hg hε j
  let p := 1+l+b*(T:ℝ)
  have hb : 0≤b := by dsimp [b]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  obtain ⟨A,hA,V,_,hV,hi,h⟩ := physical_conditional_energy (n:=n) (M:=M) hν hg hε T hp
  refine ⟨L*Real.exp (K*T),p*A,by positivity,mul_nonneg hp.le hA,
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
  have hs := lip U hU _ _ (hx t ht) (hy t ht)
  have he : Real.exp (l*U)*Real.exp ((K+b*U)*t) ≤ Real.exp (K*T)*Real.exp (p*A*(E x+E y))*Real.exp (p*V w) := by
    simp only [←Real.exp_add,Real.exp_le_exp]
    have ht' := mul_le_mul_of_nonneg_left ht.2 (by dsimp [K]; positivity : 0≤K+b*U)
    dsimp only [p,U] at ht' hU ⊢
    linarith only [ht',hU]
  apply hs.trans ((mul_le_mul_of_nonneg_left hxy (mul_nonneg hL (Real.exp_pos _).le)).trans ?_)
  calc
    _ = (L*dist x y)*(Real.exp (l*U)*Real.exp ((K+b*U)*t)) := by dsimp only [K,b]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left he (mul_nonneg hL (dist_nonneg (x:=x) (y:=y))) using 1; ring

/-- Actual later-time test in Gibbs L². Its Lipschitz bound allows the
initial state to vary and it is uniform in the subsequent time and bias. -/
theorem propagated_storage_control (hn : 0<n) (T : ℝ≥0) :
    ∃ C k : ℝ, 0≤C ∧ 0≤k ∧ ∀ d : ℝ, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
      MemLp (propagatedStorage (n:=n) (M:=M) ν g ε j d t) 2 (gibbs n M ν g ε) ∧
      ∀ x y : Phase n M, |propagatedStorage ν g ε j d t x-propagatedStorage ν g ε j d t y| ≤
        C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y := by
  obtain ⟨C,k,hC,hk,W,hW,hW0,hxy⟩ := conditional_storage_initial_lipschitz (n:=n) (M:=M) hν hg hε j T
  obtain ⟨L,hL,hl⟩ := conditional_storage_bound (M:=M) hν hg hε j hn T
  let J := ∫ w,W w ∂bathLaw M
  have hJ : 0≤J := integral_nonneg hW0
  refine ⟨C*J,k,mul_nonneg hC hJ,hk,?_⟩
  intro d hd t ht
  have hm := (terminal_storage_measurable_at (n:=n) (M:=M) hν hg hε j d t).stronglyMeasurable.integral_prod_right' (ν:=bathLaw M)
  constructor
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    let H := energy (n:=n) (M:=M) ν g ε
    have hi := (gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)).const_mul ((4*L)^2)
    apply hi.mono' (hm.measurable.pow_const 2).aestronglyMeasurable
    apply ae_of_all; intro x
    have he : 1+H x≤4*Real.exp (H x/4) := by linarith [Real.add_one_le_exp (H x/4)]
    have hb := (hl x d hd t ht).2.trans (mul_le_mul_of_nonneg_left he hL)
    change ‖(propagatedStorage ν g ε j d t x)^2‖ ≤ (4*L)^2*Real.exp ((1/2)*H x)
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq
    rw [mul_pow,mul_pow,←Real.exp_nat_mul]; push_cast; rw [show 2*(H x/4)=(1/2)*H x by ring]; ring
  · intro x y
    let D := C*Real.exp (k*(Real.sqrt (energy ν g ε x)+Real.sqrt (energy ν g ε y)))*dist x y
    unfold propagatedStorage
    rw [← integral_sub (hl x d hd t ht).1 (hl y d hd t ht).1]
    apply (norm_integral_le_of_norm_le (f:=fun w => planeStorage ν g ε j (microPath ν g ε d (x,w) t)-planeStorage ν g ε j (microPath ν g ε d (y,w) t)) (hW.const_mul D) (ae_of_all _ (fun w => hxy x y w d hd t ht))).trans_eq
    rw [integral_const_mul]; dsimp only [J,D]; ring

/-- The genuine evolved plane storage is already admissible for the L²
reservoir score. The separate drift comparison for this test remains. -/
theorem storage_bathOnly_score (hn : 0<n) (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let f := propagatedStorage (n:=n) (M:=M) ν g ε j d u
    Tendsto (fun t => ((∫ z,f (bathOnlyState d z t) ∂preparedLaw n M ν g ε)-
      (∫ z,f (bathOnlyState 0 z t) ∂preparedLaw n M ν g ε))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(d*sigma x.2)*f x ∂gibbs n M ν g ε)) := by
  obtain ⟨_,_,_,_,ht⟩ := propagated_storage_control (M:=M) hν hg hε j hn u
  exact physical_bathOnly_weak_score hν hg hε hn hd (ht d hd u ⟨u.coe_nonneg,le_rfl⟩).1


end
end SlabHeat3D
