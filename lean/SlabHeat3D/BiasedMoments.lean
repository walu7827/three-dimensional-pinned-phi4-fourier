import SlabHeat3D.PhysicalHeat
/-! Time-integrated momentum control without a stationarity assumption on the biased dynamics. -/
namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Net added momentum from the original two baths over the time interval starting at zero. -/
def centeredDrive (d : ℝ) (z : PreparedSample n M) (t : ℝ) : Field n M :=
  (actualDrive d z t).2 - (actualDrive d z 0).2

/-- A finite-time sample bound from the initial energy and the time integral of
the cost of the actual momentum drive. -/
def driveBudget (ν g ε d : ℝ) (T : ℝ≥0) (z : PreparedSample n M) :=
  (energy ν g ε z.1 + ∫ u in (0:ℝ)..T, |driveEnergyCost ν g ε (centeredDrive d z u)|)*Real.exp (4*(T:ℝ))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

theorem biased_momentum_sq_le (d : ℝ) (T : ℝ≥0) (z : PreparedSample n M) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) (i : Site n M) :
    ((microPath ν g ε d z t).2 i)^2 ≤ 4*driveBudget ν g ε d T z + 2*(centeredDrive d z t i)^2 := by
  let X := microPath ν g ε d z
  let Z := centeredDrive d z
  let Y := fun t : ℝ => X t - ((0,Z t) : Phase n M)
  let F := fun t => energy ν g ε (Y t)
  let K := fun t => |driveEnergyCost ν g ε (Z t)|
  let C := fun t : ℝ => ∫ u in (0:ℝ)..t, K u
  let A := fun t : ℝ => F t + (C T - C t)
  have hx := preparedState_record hν hg hε d T z
  have hZ : Continuous Z := (actualDrive_continuous d z).snd.sub continuous_const
  have hX : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hY : Continuous Y := hX.sub (continuous_const.prodMk hZ)
  have hF := (smooth_energy ν g ε).continuous.comp hY
  have cm : Continuous (driveEnergyCost (n:=n) (M:=M) ν g ε) := by unfold driveEnergyCost potential; fun_prop
  have hK : Continuous K := (cm.comp hZ).abs
  have hC : Continuous C := intervalIntegral.continuous_primitive (hK.intervalIntegrable) 0
  have h0 : F 0 = energy ν g ε z.1 := by simp [F,Y,X,microPath,preparedState_zero hν hg hε,Z,centeredDrive,show ((0,0):Phase n M)=0 from rfl]
  have htail {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) : C s ≤ C T := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable (μ:=volume) 0 s) (hK.intervalIntegrable s T)
    change _ + _ = C T at hh
    have := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hs.2 (fun u => show 0 ≤ K u from abs_nonneg _)
    change C s + (∫ u in s..(T:ℝ), K u) = C T at hh
    linarith
  let F' := fun t => fderiv ℝ (energy ν g ε) (Y t) (slabDrift ν g ε (X t))
  have hd (s) (hs : s ∈ Ico 0 (T:ℝ)) : HasDerivWithinAt A (F' s-K s) (Ici s) s := by
    have hy := hx.deriv_sub_drive (smooth_slabDrift ν g ε).continuous hs
    have hyy : HasDerivWithinAt Y (slabDrift ν g ε (X s)) (Ici s) s := by
      convert hy using 1
      ext u <;> simp [Y,X,Z,centeredDrive,actualDrive,bathKick,microPath]
    have dF := ((smooth_energy ν g ε).differentiable (by simp) (Y s)).hasFDerivAt.comp_hasDerivWithinAt s hyy
    have dC : HasDerivAt C (K s) s := intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable ..)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt
    simpa only [sub_eq_add_neg,zero_add] using dF.add ((dC.hasDerivWithinAt.neg).const_add (C T))
  have hbd (s) (hs : s ∈ Ico 0 (T:ℝ)) : F' s-K s ≤ 4*A s+0 := by
    have he : X s = ((Y s).1,(Y s).2 + Z s) := by ext i <;> simp [Y]
    have hh := shifted_energy_drift_le ν hg hε (Y s).1 (Y s).2 (Z s)
    rw [← he,Prod.mk.eta] at hh
    have hc := htail ⟨hs.1,hs.2.le⟩
    dsimp only [F',A,F,K]; linarith [le_abs_self (driveEnergyCost ν g ε (Z s))]
  have hH : 0 ≤ energy ν g ε z.1 := (show 0 ≤ (∑ s, z.1.2 s ^ 2 / 2) + ∑ s, ν^2*z.1.1 s^2/2 by positivity).trans (energy_coercive ν hg hε z.1)
  have hcT : 0≤C T := intervalIntegral.integral_nonneg_of_forall T.coe_nonneg (fun _ => abs_nonneg _)
  have hA0 : A 0 ≤ energy ν g ε z.1 + C T := by simp [A,h0,C]
  have hh := le_gronwallBound_of_liminf_deriv_right_le (f:=A) (K:=4) (ε:=0)
    (hF.add (continuous_const.sub hC)).continuousOn (fun s hs _ hr => (hd s hs).liminf_right_slope_le hr) hA0 hbd t ht
  rw [sub_zero,gronwallBound_ε0] at hh
  have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show 4*t≤4*(T:ℝ) by linarith [ht.2])) (add_nonneg hH hcT)
  have hYb : F t ≤ driveBudget ν g ε d T z := (by dsimp [A]; linarith [htail ht] : F t ≤ A t) |>.trans (hh.trans hmono)
  have hco := energy_coercive ν hg hε (Y t)
  have hi := Finset.single_le_sum (f:=fun j => (Y t).2 j^2/2) (fun j _ => by positivity) (Finset.mem_univ i)
  have hpos : 0 ≤ ∑ j, ν^2*(Y t).1 j^2/2 := by positivity
  have hrel : (Y t).2 i = (X t).2 i-Z t i := rfl
  change ((X t).2 i)^2 ≤ 4*driveBudget ν g ε d T z + 2*(Z t i)^2
  change energy ν g ε (Y t) ≤ _ at hYb
  have hb : ((X t).2 i-Z t i)^2 ≤ 2*driveBudget ν g ε d T z := by
    rw [←hrel]; linarith only [hi,hco,hpos,hYb]
  nlinarith only [hb,sq_nonneg ((X t).2 i-2*Z t i)]

/-- Product of finite-horizon Lebesgue time and the original Gibbs-prepared sample law. -/
abbrev biasTimeLaw (n M : ℕ) [NeZero M] (ν g ε : ℝ) (T : ℝ≥0) :=
  ((volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))).prod (preparedLaw n M ν g ε)

private theorem inc_mem4 (T : ℝ≥0) (i : BathPort M) :
    MemLp (fun w : ℝ × PreparedSample n M => bathIncrement i 0 w.1.toNNReal w.2) 4 (biasTimeLaw n M ν g ε T) := by
  let L := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
  letI : IsFiniteMeasure L := Real.isFiniteMeasure_restrict_Ioc _ _
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let f := fun (t : ℝ) (z : PreparedSample n M) => bathIncrement i 0 t.toNNReal z
  have hm : Measurable (uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      simpa only [f,bathIncrement,zero_add] using ((continuous_brownian (z.2 i)).comp continuous_real_toNNReal).sub
        (continuous_const (y:=portBrownian i 0 z))
    · intro t; exact bathIncrement_measurable ..
  have h4 (s : ℝ) : Integrable (fun z => (f s z)^4) P := by
    simpa only [f,← pow_mul] using (bathIncrement_sq_memLp (n:=n) hν hg hε i 0 s.toNNReal).integrable_sq
  have hi : Integrable (fun w : ℝ × PreparedSample n M => (f w.1 w.2)^4) (L.prod P) := by
    refine (integrable_prod_iff ((hm.pow_const 4).aestronglyMeasurable)).mpr ⟨ae_of_all _ h4,?_⟩
    apply Integrable.mono' (integrable_const (3*(T:ℝ)^2)) ((hm.pow_const 4).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    have aem : ∀ᵐ s ∂L, s ∈ Ioc 0 (T:ℝ) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [aem] with s hs
    have h : ∀ z, ‖(f s z)^4‖ = (f s z)^4 := fun z => Real.norm_of_nonneg (by positivity)
    change ‖∫ z, ‖(f s z)^4‖ ∂P‖ ≤ 3*(T:ℝ)^2
    simp_rw [h]
    rw [show (∫ z, (f s z)^4 ∂P)=3*(s.toNNReal:ℝ)^2 from bathIncrement_fourth_moment hν hg hε i 0 s.toNNReal]
    rw [Real.coe_toNNReal _ hs.1.le,Real.norm_of_nonneg (by positivity : 0≤3*s^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 2) (by norm_num)
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num)).mp
  simpa [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs,uncurry] using hi

private theorem drive_coord_mem4 (d : ℝ) (T : ℝ≥0) (j : Site n M) :
    MemLp (fun w : ℝ × PreparedSample n M => centeredDrive d w.2 w.1 j) 4 (biasTimeLaw n M ν g ε T) := by
  let a := if j.1 = 0 then Real.sqrt (2*(1+d/2)) else 0
  let b := if j.1 = Fin.last n then Real.sqrt (2*(1-d/2)) else 0
  have h := ((inc_mem4 (n:=n) hν hg hε T (false,j.2)).const_smul a).add ((inc_mem4 (n:=n) hν hg hε T (true,j.2)).const_smul b)
  apply (memLp_congr_ae (ae_of_all _ (fun w => ?_))).mp h
  simp only [centeredDrive,actualDrive,bathKick,faceRecord,bathIncrement,zero_add,Real.toNNReal_zero,portBrownian,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,a,b]
  split_ifs <;> ring

private theorem driveCost_integrable (d : ℝ) (T : ℝ≥0) :
    Integrable (fun w : ℝ × PreparedSample n M => driveEnergyCost ν g ε (centeredDrive d w.2 w.1)) (biasTimeLaw n M ν g ε T) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  letI : IsFiniteMeasure (biasTimeLaw n M ν g ε T) := inferInstanceAs (IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))).prod P))
  let μ := biasTimeLaw n M ν g ε T
  let W := fun j (w : ℝ × PreparedSample n M) => centeredDrive d w.2 w.1 j
  have h4 (j) : MemLp (W j) 4 μ := drive_coord_mem4 hν hg hε d T j
  have hs {f : ℝ × PreparedSample n M → ℝ} (hf : MemLp f 4 μ) : Integrable (fun w => (f w)^2) μ :=
    (hf.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_sq
  have hq (j) : Integrable (fun w => (W j w)^4) μ := by
    have hh := (h4 j).integrable_norm_pow (p:=4) (by decide)
    simpa [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs,uncurry] using hh
  have hb (i j : Site n M) : Integrable (fun w => (W i w-W j w)^2) μ := hs ((h4 i).sub (h4 j))
  unfold driveEnergyCost potential
  apply Integrable.add
  · apply Integrable.const_mul
    apply Integrable.add
    · apply integrable_finset_sum; intro j _
      exact (((hs (h4 j)).const_mul (ν^2)).div_const 2).add (((hq j).const_mul ε).div_const 4)
    · apply Integrable.const_mul
      exact (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun a _ => hb (j.succ,a) (j.castSucc,a)).add
        (integrable_finset_sum _ fun s _ => (hb (s.1,shiftY s.2) s).add (hb (s.1,shiftZ s.2) s))
  · exact integrable_finset_sum _ fun s _ => ((hs (h4 s)).const_mul (friction s)).div_const 4

theorem driveBudget_integrable (d : ℝ) (T : ℝ≥0) :
    Integrable (driveBudget ν g ε d T) P := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have hH : Integrable (energy ν g ε) (gibbs n M ν g ε) := by
    apply Integrable.mono' ((gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)).const_mul 2) (smooth_energy ν g ε).continuous.aestronglyMeasurable
    filter_upwards with x
    have hn := energy_coercive ν hg hε x
    have hpos : 0 ≤ energy ν g ε x := (show 0 ≤ (∑ j, x.2 j^2/2) + ∑ j, ν^2*x.1 j^2/2 by positivity).trans hn
    rw [Real.norm_of_nonneg hpos]; nlinarith [Real.add_one_le_exp ((1/2)*energy ν g ε x)]
  have hi := (driveCost_integrable (n:=n) (M:=M) hν hg hε d T).abs.integral_prod_right
  have h0 := hH.comp_fst (bathLaw M)
  unfold driveBudget
  simpa only [Pi.add_apply,intervalIntegral.integral_of_le T.coe_nonneg] using (h0.add hi).mul_const (Real.exp (4*(T:ℝ)))


/-- The original, uncut single-site squared momentum is time/sample integrable at physical bias. -/
theorem biased_momentum_square_integrable (d : ℝ) (T : ℝ≥0) (j : Site n M) :
    Integrable (fun w : ℝ × PreparedSample n M => ((microPath ν g ε d w.2 w.1).2 j)^2) (biasTimeLaw n M ν g ε T) := by
  let L := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
  letI : IsFiniteMeasure L := Real.isFiniteMeasure_restrict_Ioc _ _
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  letI : IsFiniteMeasure (biasTimeLaw n M ν g ε T) := inferInstanceAs (IsFiniteMeasure (L.prod P))
  let W := fun w : ℝ × PreparedSample n M => centeredDrive d w.2 w.1 j
  have hw : MemLp W 2 (L.prod P) := (drive_coord_mem4 hν hg hε d T j).mono_exponent (by norm_num)
  have hx : Measurable (fun w : ℝ × PreparedSample n M => microPath ν g ε d w.2 w.1) := by
    apply measurable_uncurry_of_continuous_of_measurable (u:=fun s z => microPath ν g ε d z s)
    · intro z; exact (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
    · intro s; exact (((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted s.toNNReal).mono ((bathFiltration n M).le _) le_rfl)
  have hs : Measurable (fun w : ℝ × PreparedSample n M => ((microPath ν g ε d w.2 w.1).2 j)^2) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp hx)).pow_const 2
  apply Integrable.mono' ((((driveBudget_integrable hν hg hε d T).comp_snd L).const_mul 4).add (hw.integrable_sq.const_mul 2)) hs.aestronglyMeasurable
  have aem : ∀ᵐ w ∂L.prod P, w.1 ∈ Ioc 0 (T:ℝ) := Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [aem] with w h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact biased_momentum_sq_le hν hg hε d T w.2 ⟨h.1.le,h.2⟩ j

/-- Fubini applies to the unbounded signed physical source under the biased prepared law. -/
theorem biased_source_time_integrable (d : ℝ) (T : ℝ≥0) :
    Integrable (fun w : ℝ × PreparedSample n M => sigma (microPath ν g ε d w.2 w.1).2) (biasTimeLaw n M ν g ε T) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  letI : IsFiniteMeasure (biasTimeLaw n M ν g ε T) := inferInstanceAs (IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))).prod P))
  have h (j : Site n M) := (biased_momentum_square_integrable hν hg hε d T j).sub (integrable_const (1:ℝ))
  exact ((integrable_finset_sum _ (fun i _ => h (left i))).sub (integrable_finset_sum _ (fun i _ => h (right i)))).div_const 2

/-- Expected integrated source is the time integral of its true biased one-time expectations. -/
theorem biased_integrated_source_mean (d : ℝ) (T : ℝ≥0) :
    Integrable (fun z => recordS T (microPath ν g ε d z)) P ∧
    (∫ z, recordS T (microPath ν g ε d z) ∂P) =
      ∫ u in (0:ℝ)..T, ∫ z, sigma (microPath ν g ε d z u).2 ∂P := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have h := biased_source_time_integrable (n:=n) (M:=M) hν hg hε d T
  simp only [recordS,intervalIntegral.integral_of_le T.coe_nonneg]
  exact ⟨h.integral_prod_right,(integral_integral_swap (f:=fun u z => sigma (microPath ν g ε d z u).2) h).symm⟩

end
end SlabHeat3D
