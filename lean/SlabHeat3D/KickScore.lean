import SlabHeat3D.BathKickLaw
/-! The short-window score and its domination, on the authentic Gibbs space. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private def portLog (b p t : ℝ) := (p^2*(t*b)/(1+t*b)-Real.log (1+t*b))/2
private def portScore (b p t : ℝ) := (p^2/(1+t*b)^2-1/(1+t*b))*b/2

private theorem portLog_exp (b p t : ℝ) (ht : 0<1+t*b) :
    Real.exp (portLog b p t) = kickFactor (t*b) p := by
  unfold portLog kickFactor
  rw [show (p^2*(t*b)/(1+t*b)-Real.log (1+t*b))/2 =
      -(Real.log (1+t*b)/2)+p^2*(t*b)/(2*(1+t*b)) by field_simp [ht.ne']; ring,Real.exp_add,Real.exp_neg,Real.exp_half,Real.exp_log ht]

private theorem portLog_deriv (b p t : ℝ) (ht : 0<1+t*b) : HasDerivAt (portLog b p) (portScore b p t) t := by
  have hx := (hasDerivAt_id' t).mul_const b
  have hy := hx.const_add 1
  have h := ((((hx.const_mul (p^2)).div hy ht.ne').sub (hy.log ht.ne')).div_const 2)
  unfold portLog portScore
  convert h using 1
  simp only [one_mul]
  field_simp [ht.ne']; ring

def kickScore (d t : ℝ) (x : Phase n M) :=
  ∑ i : BathPort M,portScore ((portAmp d i)^2) (x.2 (heatSite i)) t

theorem kickDensity_zero (d : ℝ) (x : Phase n M) : kickDensity d 0 x=1 := by simp [kickDensity,kickFactor]

theorem kickDensity_hasDerivAt (d : ℝ) {t : ℝ} (ht : 0≤t) (x : Phase n M) :
    HasDerivAt (fun r => kickDensity d r x) (kickDensity d t x*kickScore d t x) t := by
  let a := fun i : BathPort M => (portAmp d i)^2
  let p := fun i : BathPort M => x.2 (heatSite i)
  let L := fun r => ∑ i,portLog (a i) (p i) r
  have hpos (i : BathPort M) : 0<1+t*a i := by dsimp [a]; positivity
  have h := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => portLog_deriv (a i) (p i) t (hpos i))).exp
  have he : ∀ᶠ r in 𝓝 t, ∀ i, 0<1+r*a i := Filter.eventually_all.mpr (fun i => (show ContinuousAt (fun r : ℝ => 1+r*a i) t by fun_prop).tendsto.eventually (lt_mem_nhds (hpos i)))
  have eq : (fun r => kickDensity d r x) =ᶠ[𝓝 t] (fun r => Real.exp (L r)) := by
    filter_upwards [he] with r hr
    dsimp only [L]; rw [Real.exp_sum]; unfold kickDensity
    exact Finset.prod_congr rfl (fun i _ => (portLog_exp _ _ _ (hr i)).symm)
  rw [show kickDensity d t x=Real.exp (L t) from eq.self_of_nhds]
  apply h.congr_of_eventuallyEq eq

omit [NeZero M] in
private theorem portAmp_sq (d : ℝ) (hd : |d|≤2) (i : BathPort M) :
    (portAmp d i)^2 = if i.1 then 2-d else 2+d := by
  unfold portAmp; split_ifs <;> rw [Real.sq_sqrt (by linarith [(abs_le.mp hd).1,(abs_le.mp hd).2])] <;> ring

/-- The first-window density difference has the signed physical heat source
as its exact pointwise time derivative, with the original bias factor. -/
theorem physical_kick_score (d : ℝ) (hd : |d|≤2) (x : Phase n M) :
    HasDerivAt (fun t => kickDensity d t x-kickDensity 0 t x) (d*sigma x.2) 0 := by
  have h := (kickDensity_hasDerivAt d (t:=0) le_rfl x).sub (kickDensity_hasDerivAt 0 (t:=0) le_rfl x)
  simp only [kickDensity_zero,one_mul] at h
  convert h using 1
  unfold kickScore portScore sigma
  simp_rw [portAmp_sq d hd,portAmp_sq 0 (by norm_num)]
  conv_rhs => rw [Fintype.sum_prod_type (f:=fun i : BathPort M => _),Fintype.sum_bool,Fintype.sum_prod_type (f:=fun i : BathPort M => _),Fintype.sum_bool]
  simp only [heatSite,if_false,if_true,Bool.false_eq_true,zero_mul,add_zero,one_pow,div_one,sub_zero]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  ring


private def faceSquares (x : Phase n M) := ∑ i : BathPort M,(x.2 (heatSite i))^2

private theorem faceSquares_energy (hn : 0<n) (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (x : Phase n M) : faceSquares x ≤ 2*energy ν g ε x := by
  classical
  have hinj : Function.Injective (heatSite (n:=n) (M:=M)) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c <;> simp only [heatSite,Bool.false_eq_true,if_false,if_true] at he
    · exact Prod.ext rfl (congrArg (fun j : Site n M => j.2) he)
    · exact (faces_disjoint hn i j he).elim
    · exact (faces_disjoint hn j i he.symm).elim
    · exact Prod.ext rfl (congrArg (fun j : Site n M => j.2) he)
  let F := fun j : Site n M => (x.2 j)^2/2
  have h : (∑ i : BathPort M,F (heatSite i)) ≤ ∑ j,F j :=
    (Finset.sum_image (s:=Finset.univ) (f:=F) (fun _ _ _ _ he => hinj he)).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by dsimp [F]; positivity))
  have hk := energy_coercive ν hg hε x
  have hq : 0≤∑ j : Site n M,ν^2*x.1 j^2/2 := by positivity
  dsimp only [F] at h; rw [←Finset.sum_div] at h; unfold faceSquares
  linarith

private theorem kickDensity_bound {d t : ℝ} (hd : |d|≤2) (ht : 0≤t) (hsmall : t≤1/16) (x : Phase n M) :
    0 < kickDensity d t x ∧ kickDensity d t x ≤ Real.exp (faceSquares x/8) := by
  let a := fun i : BathPort M => (portAmp d i)^2
  have ha (i) : 0≤a i := sq_nonneg _
  have h4 (i) : a i≤4 := by dsimp [a]; rw [portAmp_sq d hd]; split <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have hl (i : BathPort M) : portLog (a i) (x.2 (heatSite i)) t ≤ (x.2 (heatSite i))^2/8 := by
    let P := (x.2 (heatSite i))^2
    have hp : 0≤P := sq_nonneg _
    have h1 : 1≤1+t*a i := by linarith [mul_nonneg ht (ha i)]
    have h2 : t*a i≤1/4 := by nlinarith only [mul_le_mul hsmall (h4 i) (ha i) (by norm_num : (0:ℝ)≤1/16)]
    have h3 := div_le_self (mul_nonneg hp (mul_nonneg ht (ha i))) h1
    unfold portLog; change (P*(t*a i)/(1+t*a i)-_)/2 ≤ P/8
    nlinarith only [Real.log_nonneg h1,h3,mul_le_mul_of_nonneg_left h2 hp]
  have he : kickDensity d t x = Real.exp (∑ i,portLog (a i) (x.2 (heatSite i)) t) := by
    rw [Real.exp_sum]; apply Finset.prod_congr rfl
    intro i _; exact (portLog_exp _ _ _ (by linarith [mul_nonneg ht (ha i)])).symm
  rw [he]
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_⟩
  unfold faceSquares; rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => hl i

private theorem kickScore_bound {d t : ℝ} (hd : |d|≤2) (ht : 0≤t) (x : Phase n M) :
    |kickScore d t x| ≤ 2*(faceSquares x + Fintype.card (BathPort M)) := by
  let a := fun i : BathPort M => (portAmp d i)^2
  have ha (i) : 0≤a i := sq_nonneg _
  have h4 (i) : a i≤4 := by dsimp [a]; rw [portAmp_sq d hd]; split <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have hp (i : BathPort M) : |portScore (a i) (x.2 (heatSite i)) t| ≤ 2*((x.2 (heatSite i))^2+1) := by
    let P := (x.2 (heatSite i))^2
    let s := 1+t*a i
    have hs : 1≤s := by dsimp [s]; linarith [mul_nonneg ht (ha i)]
    have hP : 0≤P := sq_nonneg _
    have hQ : 1≤s^2 := by nlinarith
    have hv := div_le_self hP hQ
    have hw := div_le_self zero_le_one hs
    have hs' : 0≤s := le_trans zero_le_one hs
    have hab : |P/s^2-1/s|≤P+1 := abs_le.mpr ⟨by linarith [div_nonneg hP (sq_nonneg s)],by linarith [one_div_nonneg.mpr hs']⟩
    unfold portScore; change |(P/s^2-1/s)*a i/2|≤_
    rw [abs_div,abs_mul,abs_of_nonneg (ha i),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hab (h4 i) (ha i) (by linarith : 0≤P+1)]
  unfold kickScore
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)).trans_eq ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp [faceSquares]



variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

/-- One common square-integrable bound for the density and its time
derivative on every physical bias and a fixed interval right of zero. -/
theorem physical_kick_envelope (hn : 0<n) :
    ∃ B : Phase n M → ℝ, MemLp B 2 G ∧ (∀ x,0≤B x) ∧
      ∀ d : ℝ, |d|≤2 → ∀ t ∈ Icc (0:ℝ) (1/16), ∀ x,
        kickDensity d t x ≤ B x ∧ |kickDensity d t x*kickScore d t x| ≤ B x := by
  let H := energy (n:=n) (M:=M) ν g ε
  let m : ℝ := Fintype.card (BathPort M)
  let C : ℝ := 33+2*m
  let B := fun x => C*Real.exp (3*H x/8)
  have hm : 0≤m := by dsimp [m]; positivity
  have hC : 1≤C := by dsimp [C]; linarith
  have hmB : Measurable B := by dsimp [B,H]; exact measurable_const.mul (((smooth_energy ν g ε).continuous.measurable.const_mul _).div_const _).exp
  have hi : MemLp B 2 G := by
    apply (memLp_two_iff_integrable_sq hmB.aestronglyMeasurable).mpr
    have he := (gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=3/4) (by norm_num)).const_mul (C^2)
    apply he.congr (ae_of_all _ fun x => ?_)
    change C^2*Real.exp ((3/4)*H x)=(C*Real.exp (3*H x/8))^2
    rw [mul_pow,←Real.exp_nat_mul]; congr 2; push_cast; ring
  have hB0 x : 0≤B x := mul_nonneg (zero_le_one.trans hC) (Real.exp_pos _).le
  refine ⟨B,hi,hB0,?_⟩
  intro d hd t ht x
  have hs := faceSquares_energy hn ν hg hε x
  have hS : 0≤faceSquares x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0≤H x := by change _≤2*H x at hs; linarith
  have hR := kickDensity_bound hd ht.1 ht.2 x
  have hbase : kickDensity d t x ≤ Real.exp (H x/4) :=
    hR.2.trans (Real.exp_le_exp.mpr (by change _≤2*H x at hs; linarith))
  have hV : 1≤Real.exp (H x/8) := Real.one_le_exp (by positivity)
  have hpoly : |kickScore d t x| ≤ C*Real.exp (H x/8) := by
    apply (kickScore_bound hd ht.1 x).trans
    change 2*(faceSquares x+m)≤C*_
    change _≤2*H x at hs; dsimp only [C]
    nlinarith only [hs,hV,Real.add_one_le_exp (H x/8),mul_le_mul_of_nonneg_left hV hm]
  have hbig : Real.exp (H x/4)*(C*Real.exp (H x/8))=B x := by
    dsimp only [B]; rw [mul_left_comm,←Real.exp_add]; congr 2; ring
  refine ⟨hbase.trans ?_,?_⟩
  · rw [←hbig]
    apply le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hC hV)
  · rw [abs_mul,abs_of_pos hR.1,←hbig]
    exact mul_le_mul hbase hpoly (abs_nonneg _) (Real.exp_pos _).le

def kickQuotient (d t : ℝ) (x : Phase n M) := (kickDensity d t x-kickDensity 0 t x)/t

omit hν hg hε in
theorem physical_kick_quotient_tendsto {d : ℝ} (hd : |d|≤2) (x : Phase n M) :
    Tendsto (fun t => kickQuotient d t x) (𝓝[>] (0:ℝ)) (𝓝 (d*sigma x.2)) := by
  have h := (physical_kick_score d hd x).tendsto_slope.mono_left
    (nhdsWithin_mono _ (fun t (ht : 0<t) => ne_of_gt ht))
  apply h.congr; intro t; simp [slope_def_field,kickDensity_zero,kickQuotient]

omit hν hg hε in
private theorem quotient_measurable (d t : ℝ) : Measurable (kickQuotient (n:=n) (M:=M) d t) := by
  unfold kickQuotient kickDensity kickFactor; fun_prop

/-- The actual short-window difference quotients have a common L² envelope
near zero and converge pointwise to the physical signed source. -/
theorem physical_kick_quotient_domination (hn : 0<n) {d : ℝ} (hd : |d|≤2) :
    ∃ B : Phase n M → ℝ, MemLp B 2 G ∧ (∀ x,0≤B x) ∧
      (∀ t ∈ Ioc (0:ℝ) (1/16), ∀ x, |kickQuotient d t x| ≤ B x) ∧
      (∀ x, |d*sigma x.2| ≤ B x) := by
  obtain ⟨C,hC,hC0,h⟩ := physical_kick_envelope (n:=n) (M:=M) hν hg hε hn
  let B := fun x => 2*C x
  have hm : MemLp B 2 G := hC.const_mul 2
  have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/16)) (x : Phase n M) : |kickQuotient d t x| ≤ B x := by
    let F := fun r => kickDensity d r x-kickDensity 0 r x
    let V := fun r => kickDensity d r x*kickScore d r x-kickDensity 0 r x*kickScore 0 r x
    have hder (r) (hr : r ∈ Icc 0 t) : HasDerivWithinAt F (V r) (Icc 0 t) r :=
      ((kickDensity_hasDerivAt d hr.1 x).sub (kickDensity_hasDerivAt 0 hr.1 x)).hasDerivWithinAt
    have hv (r) (hr : r ∈ Ico 0 t) : ‖V r‖≤B x := by
      have hr' : r ∈ Icc (0:ℝ) (1/16) := ⟨hr.1,hr.2.le.trans ht.2⟩
      exact (norm_sub_le ..).trans (by dsimp only [B]; rw [two_mul]; exact add_le_add (h d hd r hr' x).2 (h 0 (by norm_num) r hr' x).2)
    have he := norm_image_sub_le_of_norm_deriv_le_segment' hder hv t ⟨ht.1.le,le_rfl⟩
    simp only [F,kickDensity_zero,sub_self,sub_zero,Real.norm_eq_abs] at he
    unfold kickQuotient; rw [abs_div,abs_of_pos ht.1]; exact (div_le_iff₀ ht.1).mpr he
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) (1/16) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with t ht hl using ⟨ht,le_of_lt hl⟩
  exact ⟨B,hm,fun x => mul_nonneg (by norm_num) (hC0 x),hb,fun x =>
    le_of_tendsto (physical_kick_quotient_tendsto hd x).abs (hw.mono (fun t ht => hb t ht x))⟩

/-- Mean-square convergence to d σ in the genuine interacting Gibbs measure. -/
theorem physical_kick_mean_square (hn : 0<n) {d : ℝ} (hd : |d|≤2) :
    Tendsto (fun t => ∫ x,(kickQuotient d t x-d*sigma x.2)^2 ∂G) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B,hB,_,hb,hs⟩ := physical_kick_quotient_domination (n:=n) (M:=M) hν hg hε hn hd
  have hi := (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  have hm (t) := ((quotient_measurable (n:=n) (M:=M) d t).sub (sigma_phase_continuous.measurable.const_mul d)).pow_const 2
  have hz : (∫ _ : Phase n M, (0:ℝ) ∂G)=0 := by simp
  conv_rhs => rw [←hz]
  refine tendsto_integral_filter_of_dominated_convergence (μ:=G) (l:=𝓝[>] (0:ℝ)) (f:=fun _ => (0:ℝ))
    (F:=fun t x => (kickQuotient d t x-d*sigma x.2)^2) (fun x => 4*B x^2)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) ?_ (hi.const_mul 4) ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with t ht hl
    apply ae_of_all; intro x
    have h := (norm_sub_le (kickQuotient d t x) (d*sigma x.2)).trans (add_le_add (hb t ⟨ht,le_of_lt hl⟩ x) (hs x))
    simp only [Real.norm_eq_abs,abs_pow,sq_abs]
    rw [←sq_abs (kickQuotient d t x-d*sigma x.2)]
    nlinarith only [sq_le_sq' ((by linarith [abs_nonneg (kickQuotient d t x-d*sigma x.2),le_trans (abs_nonneg _) (hs x)] : -(B x+B x)≤|kickQuotient d t x-d*sigma x.2|)) h]
  · apply ae_of_all; intro x
    simpa only [sub_self,zero_pow (by norm_num : 2≠0)] using ((physical_kick_quotient_tendsto hd x).sub (tendsto_const_nhds (x:=d*sigma x.2))).pow 2



omit hν hg hε in
/-- Each surface quadratic term is taken once, so the absolute signed source
is at most the total energy on slabs with distinct left and right faces. -/
theorem physical_sigma_energy_le (hn : 0<n) (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (x : Phase n M) :
    |sigma x.2| ≤ energy ν g ε x := by
  let L := ∑ i : Face M,(x.2 (left i))^2
  let R := ∑ i : Face M,(x.2 (right i))^2
  have hl : 0≤L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0≤R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : sigma x.2=(L-R)/2 := by simp [sigma,L,R,Finset.sum_sub_distrib]
  have he := faceSquares_energy hn ν hg hε x
  have hsum : faceSquares x=L+R := by
    unfold faceSquares; rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [heatSite,L,R,add_comm]
  rw [hsum] at he; rw [hs,abs_le]; constructor <;> linarith


end
end SlabHeat3D
