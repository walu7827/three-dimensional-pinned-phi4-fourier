import SlabHeat3D.BathTailMoment

/-! A common, sample-measurable energy majorant for all physical temperature
biases on a fixed finite horizon. Its square root has any prescribed
exponential moment after choosing the Brownian time mesh. -/
namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem sqrt_sum_bound {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem sqrt_budget {H D E A B C r : ℝ} (hD : 0≤D) (hE : 0≤E) (hA : 0≤A)
    (hB : 0≤B) (hC : 0≤C) (hr : 0≤r) (hb : H≤D*E+A+B*r^2+C*r^4) :
    Real.sqrt H ≤ Real.sqrt D*Real.sqrt E + (Real.sqrt C+1)*r^2 + (Real.sqrt A+B/4) := by
  have h1 := sqrt_sum_bound (x:=D*E+A+B*r^2) (y:=C*r^4) (by positivity) (by positivity)
  have h2 := sqrt_sum_bound (x:=D*E+A) (y:=B*r^2) (by positivity) (by positivity)
  have h3 := sqrt_sum_bound (mul_nonneg hD hE) hA
  have h4 := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul hC,show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg r)] at h1
  rw [show (r^2)^2=r^4 by ring] at h1
  rw [Real.sqrt_mul hB,Real.sqrt_sq hr] at h2
  rw [Real.sqrt_mul hD] at h3
  nlinarith only [h1,h2,h3,h4,sq_nonneg (r-Real.sqrt B/2),Real.sq_sqrt hB]

private theorem cell_cover {h : ℝ} (N : ℕ) (hn : 0<N) {t : ℝ}
    (ht : t ∈ Icc 0 ((N:ℝ)*h)) :
    ∃ j : Fin N, t ∈ Icc ((j.val:ℝ)*h) ((j.val:ℝ)*h+h) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hprev : t≤(k:ℝ)*h ∧ 0<k
    · obtain ⟨j,hj⟩ := ih hprev.2 ⟨ht.1,hprev.1⟩
      exact ⟨j.castSucc,hj⟩
    · refine ⟨Fin.last k,?_,?_⟩
      · change (k:ℝ)*h≤t
        by_cases hk : k=0
        · simpa [hk] using ht.1
        · exact le_of_not_ge (fun ht' => hprev ⟨ht',Nat.pos_of_ne_zero hk⟩)
      · simpa [Nat.cast_succ,add_mul] using ht.2

private theorem gibbs_sqrt_moment {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (p : ℝ) :
    Integrable (fun z : PreparedSample n M => Real.exp (p*Real.sqrt (energy ν g ε z.1))) (preparedLaw n M ν g ε) := by
  have h := ((gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)).comp_fst
    (bathLaw M)).const_mul (Real.exp (p^2/2))
  refine h.mono' (measurable_const.mul (((smooth_energy ν g ε).continuous.measurable.comp measurable_fst).sqrt)).exp.aestronglyMeasurable (ae_of_all _ (fun z => ?_))
  have he := energy_coercive ν hg hε z.1
  have hn : 0≤energy ν g ε z.1 := (show 0≤(∑ i,z.1.2 i^2/2)+∑ i,ν^2*z.1.1 i^2/2 by positivity).trans he
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp _ ≤ Real.exp _*Real.exp _
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith only [sq_nonneg (p-Real.sqrt (energy ν g ε z.1)),Real.sq_sqrt hn]

/-- For any prescribed exponential rate the same measurable envelope bounds
the square root of the original energy at every time and every |d| ≤ 2.
The envelope may depend on the rate, the horizon and the fixed slab. -/
private theorem separated_energy_data {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) {p : ℝ} (hp : 0<p) :
    ∃ U : PreparedSample n M → ℝ, Measurable U ∧ (∀ z, 0≤U z) ∧
      Integrable (fun z => Real.exp (p*U z)) (preparedLaw n M ν g ε) ∧
      (∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc 0 (T:ℝ), Real.sqrt (energy ν g ε (microPath ν g ε d z t)) ≤ U z) ∧
      ∃ A : ℝ, 0≤A ∧ ∃ V : BathSample M → ℝ, Measurable V ∧ (∀ w, 0≤V w) ∧
        Integrable (fun w => Real.exp (p*V w)) (bathLaw M) ∧
        ∀ z, U z=A*Real.sqrt (energy ν g ε z.1)+V z.2 := by
  obtain ⟨C,hC,hphys⟩ := physical_oscillation_energy (n:=n) (M:=M) hν hg hε
  let L : ℝ≥0 := T+1
  have hL : 0<(L:ℝ) := by dsimp [L]; positivity
  let D := Real.exp (5*(L:ℝ))
  let A := D*(L:ℝ)*C
  let K := Real.sqrt (256*A)+1
  have hD : 0<D := Real.exp_pos _
  have hA : 0≤A := mul_nonneg (mul_nonneg hD.le hL.le) hC
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(L:ℝ)*p*K)
  have hN0 : 0<(N:ℝ) := lt_trans (by positivity) hN
  let h := L/(N:ℝ≥0)
  have hh : 0<h := div_pos (by exact_mod_cast hL) (by exact_mod_cast hN0)
  have hlen : (N:ℝ)*(h:ℝ)=(L:ℝ) := by change (N:ℝ)*((L:ℝ)/(N:ℝ))=_; field_simp
  have hβ : 2*p*K<1/(2*(h:ℝ)) := by
    apply (lt_div_iff₀ (by positivity : 0<2*(h:ℝ))).mpr
    change (2*p*K)*(2*((L:ℝ)/(N:ℝ))) < 1
    field_simp
    linarith only [hN]
  let R := fun z : PreparedSample n M => ‖meshNoise h N z‖
  let E := fun z : PreparedSample n M => energy ν g ε z.1
  let B := D*(N:ℝ)*(1+1/(h:ℝ))*(Fintype.card (Site n M):ℝ)*8
  let J := Real.sqrt A+B/4
  let U := fun z => Real.sqrt D*Real.sqrt (E z)+K*(R z)^2 + J
  have hB : 0≤B := by dsimp [B]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hmR : Measurable R := (meshNoise_measurable (n:=n) (M:=M) h N).norm
  have hmE : Measurable E := (smooth_energy ν g ε).continuous.measurable.comp measurable_fst
  have hm : Measurable U := ((measurable_const.mul hmE.sqrt).add (measurable_const.mul (hmR.pow_const 2))).add measurable_const
  refine ⟨U,hm,fun z => by dsimp only [U]; positivity,?_,?_,?_⟩
  · have h1 := gibbs_sqrt_moment (n:=n) (M:=M) hν hg hε (2*p*Real.sqrt D)
    have h2 := meshNoise_exp_square_integrable (n:=n) (M:=M) hν hg hε hh N (by positivity) hβ
    refine ((h1.add h2).const_mul (Real.exp (p*J))).mono' (measurable_const.mul hm).exp.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (p*(Real.sqrt D*Real.sqrt (E z)+K*(R z)^2+J)) ≤
      Real.exp (p*J)*(Real.exp ((2*p*Real.sqrt D)*Real.sqrt (E z))+Real.exp ((2*p*K)*(R z)^2))
    rw [mul_add,Real.exp_add,mul_comm _ (Real.exp (p*J))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total (Real.sqrt D*Real.sqrt (E z)) (K*(R z)^2) with h'|h'
    · exact (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h' hp.le] :
        p*(Real.sqrt D*Real.sqrt (E z)+K*(R z)^2)≤2*p*K*(R z)^2)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h' hp.le] :
        p*(Real.sqrt D*Real.sqrt (E z)+K*(R z)^2)≤2*p*Real.sqrt D*Real.sqrt (E z))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · intro z d hd t ht
    obtain ⟨j,hj⟩ := cell_cover (h:=(h:ℝ)) N (by exact_mod_cast hN0) (t:=t)
      ⟨ht.1,by rw [hlen]; exact ht.2.trans (by simp [L])⟩
    have hx := hphys h hh N z d hd j t hj
    rw [hlen] at hx
    have hE : 0≤E z := (show 0≤(∑ i,z.1.2 i^2/2)+∑ i,ν^2*z.1.1 i^2/2 by positivity).trans (energy_coercive ν hg hε _)
    apply sqrt_budget hD.le hE hA hB (by positivity : 0≤256*A) (norm_nonneg (meshNoise h N z))
    apply hx.trans_eq
    dsimp only [E,D,A,B,R]
    ring

  · let V := fun w : BathSample M => K*(R (0,w))^2+J
    have hmV : Measurable V := ((hmR.comp (measurable_const.prodMk measurable_id)).pow_const 2 |>.const_mul K).add_const J
    have h2 := meshNoise_exp_square_integrable (n:=n) (M:=M) hν hg hε hh N (b:=p*K)
      (mul_pos hp hK) (lt_trans (by nlinarith only [mul_pos hp hK] : p*K<2*p*K) hβ)
    letI := gibbs_probability (n:=n) (M:=M) hν hg hε
    have hy : Measurable (fun w : BathSample M => Real.exp ((p*K)*(R (0,w))^2)) :=
      (((hmR.comp (measurable_const.prodMk measurable_id)).pow_const 2).const_mul (p*K)).exp
    have hi := (measurePreserving_snd (μ:=gibbs n M ν g ε) (ν:=bathLaw M)).integrable_comp hy.aestronglyMeasurable |>.mp h2
    refine ⟨Real.sqrt D,Real.sqrt_nonneg _,V,hmV,fun w => add_nonneg (mul_nonneg hK.le (sq_nonneg _)) hJ,?_,?_⟩
    · apply (hi.mul_const (Real.exp (p*J))).congr
      apply ae_of_all; intro w
      change Real.exp ((p*K)*(R (0,w))^2)*Real.exp (p*J)=Real.exp (p*(K*(R (0,w))^2+J))
      rw [←Real.exp_add]; congr 1; ring
    · intro z; change _ = _+(K*(R (0,z.2))^2+J)
      change Real.sqrt D*Real.sqrt (E z)+K*(R z)^2+J = Real.sqrt D*Real.sqrt (E z)+(K*(R z)^2+J)
      ring

/-- Fixed-horizon path energy with deterministic initial-state dependence
and a random term that depends only on the reservoir sample. -/
theorem physical_conditional_energy {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) {p : ℝ} (hp : 0<p) :
    ∃ A : ℝ, 0≤A ∧ ∃ V : BathSample M → ℝ, Measurable V ∧ (∀ w, 0≤V w) ∧
      Integrable (fun w => Real.exp (p*V w)) (bathLaw M) ∧
      ∀ (x : Phase n M) w (d : ℝ), |d|≤2 → ∀ t ∈ Icc (0:ℝ) T,
        Real.sqrt (energy ν g ε (microPath ν g ε d (x,w) t)) ≤ A*Real.sqrt (energy ν g ε x)+V w := by
  obtain ⟨U,_,_,_,hU,A,hA,V,hm,hV,hi,he⟩ := separated_energy_data (n:=n) (M:=M) hν hg hε T hp
  exact ⟨A,hA,V,hm,hV,hi,fun x w d hd t ht => (hU (x,w) d hd t ht).trans_eq (he (x,w))⟩

/-- A common measurable majorant on the full prepared space at every physical bias. -/
theorem physical_sqrt_energy_exponential {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) {p : ℝ} (hp : 0<p) :
    ∃ U : PreparedSample n M → ℝ, Measurable U ∧ (∀ z, 0≤U z) ∧
      Integrable (fun z => Real.exp (p*U z)) (preparedLaw n M ν g ε) ∧
      ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc 0 (T:ℝ), Real.sqrt (energy ν g ε (microPath ν g ε d z t)) ≤ U z := by
  obtain ⟨U,hm,h0,hi,hU,_⟩ := separated_energy_data (n:=n) (M:=M) hν hg hε T hp
  exact ⟨U,hm,h0,hi,hU⟩

end
end SlabHeat3D
