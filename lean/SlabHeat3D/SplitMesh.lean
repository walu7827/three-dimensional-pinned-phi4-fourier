import SlabHeat3D.SplitConsistency

/-! Pathwise uniform convergence on the grid and vanishing accumulated
Gibbs log-density defect on each original prepared finite-time record. -/
namespace SlabHeat3D
open MeasureTheory Filter Set Metric
open scoped NNReal BigOperators Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def splitMeshState (ν g ε : ℝ) (z : PreparedSample n M) (h : ℝ≥0) : ℕ → Phase n M
  | 0 => z.1
  | k+1 => (splitCell ν g ε h (splitMeshState ν g ε z h k,fun i => standardizedBath i ((k:ℝ≥0)*h) h z)).2

private theorem mesh_bound {d : ℕ → ℝ} {K T h b : ℝ} (hK : 0≤K) (hT : 0≤T) (hh : 0≤h) (hb : 0≤b)
    {N : ℕ} (hend : N*h=T) (hsmall : T*b*Real.exp (K*T) ≤ 1) (h0 : d 0=0)
    (hs : ∀ k<N, d k ≤ 1 → d (k+1) ≤ (1+K*h)*d k+h*b) :
    ∀ k ≤ N, d k ≤ (k:ℝ)*h*b*Real.exp (K*((k:ℝ)*h)) := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    intro hk
    have hk' : k<N := hk
    have ht : (k:ℝ)*h ≤ T := hend ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hk'.le) hh
    have he : Real.exp (K*((k:ℝ)*h)) ≤ Real.exp (K*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hK)
    have hi := ih hk'.le
    have hle := hi.trans ((mul_le_mul (mul_le_mul_of_nonneg_right ht hb) he (Real.exp_nonneg _) (mul_nonneg hT hb)).trans hsmall)
    have he1 : 1+K*h ≤ Real.exp (K*h) := by linarith only [Real.add_one_le_exp (K*h)]
    have hexp : Real.exp (K*h) * Real.exp (K*((k:ℝ)*h)) = Real.exp (K*(((k:ℝ)+1)*h)) := by rw [← Real.exp_add]; congr 1; ring
    have hge : 1 ≤ Real.exp (K*(((k:ℝ)+1)*h)) := Real.one_le_exp (by positivity)
    calc
      d (k+1) ≤ (1+K*h)*d k+h*b := hs k hk' hle
      _ ≤ (1+K*h)*((k:ℝ)*h*b*Real.exp (K*((k:ℝ)*h)))+h*b := by gcongr
      _ ≤ Real.exp (K*h)*((k:ℝ)*h*b*Real.exp (K*((k:ℝ)*h)))+h*b*Real.exp (K*(((k:ℝ)+1)*h)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right he1 (by positivity)) (le_mul_of_one_le_right (mul_nonneg hh hb) hge)
      _ = _ := by rw [show Real.exp (K*h)*((k:ℝ)*h*b*Real.exp (K*((k:ℝ)*h))) =
                 (k:ℝ)*h*b*(Real.exp (K*h)*Real.exp (K*((k:ℝ)*h))) by ring,hexp,Nat.cast_succ]; ring

/-- The whole discrete path at grid times, with the original prepared
increments, converges to the unique untruncated Langevin trajectory.
The mesh threshold may depend on the realized Brownian record. -/
theorem splitMesh_converges (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (z : PreparedSample n M) {T : ℝ≥0} (hT : 0<T) {e : ℝ} (he : 0<e) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      dist (splitMeshState ν g ε z (T/N) k) (preparedState ν g ε 0 (uniformHeatGrid T N k) z) < e := by
  let X := microPath ν g ε 0 z
  let B := slabDrift (n:=n) (M:=M) ν g ε
  let W := actualDrive (n:=n) 0 z
  have hX : Continuous X := (preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal
  have hW : Continuous W := actualDrive_continuous 0 z
  have hB := (smooth_slabDrift (n:=n) (M:=M) ν g ε).continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(T:ℝ))).exists_bound_of_continuousOn hX.continuousOn
  let R := C+1
  obtain ⟨K,hK⟩ := (smooth_slabDrift (n:=n) (M:=M) ν g ε).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Phase n M) R) (isCompact_closedBall ..)
  let E := Real.exp ((K:ℝ)*T)
  let b := min e 1 / (4*((T:ℝ)+1)*E)
  have hE : 0<E := Real.exp_pos _
  have hb : 0<b := by dsimp [b]; positivity
  have hsmall : (T:ℝ)*(2*b)*E < min e 1 := by
    have H : b * (4*((T:ℝ)+1)*E) = min e 1 := by dsimp [b]; field_simp
    nlinarith only [H,mul_pos hb hE,mul_nonneg (mul_nonneg T.coe_nonneg hb.le) hE.le]
  obtain ⟨δ,hδ,hv⟩ := cellVelocity_consistent (n:=n) (M:=M) ν g ε R hb
  obtain ⟨η,hη,hw⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
    (s:=Icc (0:ℝ) (T:ℝ)) hW.continuousOn) δ hδ
  have hcB : Continuous (fun u => B (X u)) := hB.comp hX
  obtain ⟨γ,hγ,hb'⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
    (s:=Icc (0:ℝ) (T:ℝ)) hcB.continuousOn) b hb
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const (lt_min hδ (lt_min hη hγ))
  filter_upwards [hl,eventually_ge_atTop 1] with N hN hpos
  let h := T/(N:ℝ≥0)
  let t := fun k : ℕ => (k:ℝ≥0)*h
  let τ := fun k => (t k:ℝ)
  let A := splitMeshState ν g ε z h
  let d := fun k => dist (A k) (X (τ k))
  have hr : 0 < h := div_pos hT (by exact_mod_cast (show 0<N from hpos))
  have hbound : (h:ℝ)<min δ (min η γ) := hN
  have hend : (N:ℝ)*(h:ℝ)=T := by
    have hz : (N:ℝ)≠0 := by exact_mod_cast (show 0<N from hpos).ne'
    simp [h]; field_simp
  have ht (k) : τ k = (k:ℝ)*h := by simp [τ,t]
  have hnext (k : ℕ) : τ (k+1)=τ k+h := by simp [ht,add_mul]
  have hNN (k : ℕ) : t (k+1)=t k+h := by simp [t,add_mul]
  have htmem (k) (hk : k≤N) : τ k ∈ Icc (0:ℝ) T := ⟨(t k).coe_nonneg, by rw [ht,← hend]; gcongr⟩
  have ht0 : τ 0=0 := by simp [ht]
  have d0 : d 0=0 := by simp [d,A,splitMeshState,ht0,X,microPath,preparedState_zero hν hg hε]
  have hstep (k) (hk : k<N) (hd : d k≤1) : d (k+1) ≤ (1+(K:ℝ)*h)*d k + (h:ℝ)*(2*b) := by
    let Wk := W (τ (k+1))-W (τ k)
    have hk0 := htmem k hk.le
    have hk1 := htmem (k+1) hk
    have hww := hw (τ (k+1)) hk1 (τ k) hk0 (by rw [Real.dist_eq,hnext,add_sub_cancel_left,abs_of_nonneg h.coe_nonneg]; exact hbound.trans_le ((min_le_right ..).trans (min_le_left ..)))
    have hwn : ‖Wk.2‖ < δ := (le_max_right ‖Wk.1‖ ‖Wk.2‖).trans_lt (by simpa only [dist_eq_norm,Wk] using hww)
    have hXb := hC (τ k) hk0
    have hAb : ‖A k‖ ≤ R := by
      have H := norm_le_norm_add_norm_sub' (A k) (X (τ k))
      change ‖A k-X (τ k)‖ ≤ 1 at hd
      dsimp [R]; linarith only [H,hd,hXb]
    have hc := hv (A k) hAb h (by rw [abs_of_nonneg h.coe_nonneg]; exact hbound.trans_le (min_le_left ..)) Wk.2 hwn
    have hL : dist (B (A k)) (B (X (τ k))) ≤ (K:ℝ)*d k := hK.dist_le_mul _
      (by simpa using hAb) _ (by simpa [R] using hXb.trans (by linarith : C≤C+1))
    let v := cellVelocity ν g ε (h:ℝ) (A k) Wk.2
    have hvB : ‖v-B (X (τ k))‖ ≤ b+(K:ℝ)*d k :=
      (dist_triangle _ (B (A k)) _).trans (add_le_add hc.le hL)
    have Wkp : ((0,Wk.2) : Phase n M) = Wk := by
      apply Prod.ext
      · change 0 = (0:Field n M)-0; simp
      · rfl
    have ha : A (k+1) = A k + Wk + (h:ℝ) • v := by
      change (splitCell ν g ε h (A k,fun i => standardizedBath i (t k) h z)).2 = _
      rw [splitCell_original_increment hn _ _ _ _ _ _ hr,← hNN]; exact congrArg (fun v' => A k+v'+(h:ℝ) • v) Wkp
    have hx : X (τ (k+1)) = X (τ k)+Wk+(∫ u in τ k..τ (k+1), B (X u)) := by
      have H := (preparedState_record hν hg hε 0 T z).2
      have h1 := H (τ (k+1)) hk1; have h2 := H (τ k) hk0
      change X _ = z.1 + (∫ u in (0:ℝ)..τ (k+1), B (X u)) + _ at h1
      change X _ = z.1 + (∫ u in (0:ℝ)..τ k, B (X u)) + _ at h2
      have h3 := intervalIntegral.integral_interval_sub_left (hcB.intervalIntegrable (μ:=volume) 0 (τ (k+1))) (hcB.intervalIntegrable (μ:=volume) 0 (τ k))
      dsimp only [Wk,W]; rw [h1,h2,← h3]; abel
    have hdiff : ‖(h:ℝ) • B (X (τ k))-(∫ u in τ k..τ (k+1), B (X u))‖ ≤ b*(h:ℝ) := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=τ k) (b:=τ (k+1)) (C:=b)
        (f:=fun u => B (X (τ k))-B (X u)) (by
          intro u hu; rw [uIoc_of_le (by rw [hnext]; linarith only [h.coe_nonneg])] at hu
          exact (hb' (τ k) hk0 u ⟨hk0.1.trans hu.1.le,hu.2.trans hk1.2⟩ (by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
            have hl : (h:ℝ)<γ := hbound.trans_le ((min_le_right ..).trans (min_le_right ..))
            linarith only [hu.2,hnext k,hl])).le)
      rw [intervalIntegral.integral_sub (f:=fun _ => B (X (τ k))) (g:=fun u => B (X u)) intervalIntegrable_const (hcB.intervalIntegrable ..),intervalIntegral.integral_const] at hi
      simpa only [hnext,add_sub_cancel_left,abs_of_nonneg h.coe_nonneg] using hi
    have hid : A (k+1)-X (τ (k+1)) = (A k-X (τ k)) + (h:ℝ) • (v-B (X (τ k))) +
        ((h:ℝ) • B (X (τ k))-(∫ u in τ k..τ (k+1), B (X u))) := by rw [ha,hx,smul_sub]; abel
    change ‖A (k+1)-X (τ (k+1))‖ ≤ _
    rw [hid]; apply (norm_add_le ..).trans
    have hbv : ‖(h:ℝ) • (v-B (X (τ k)))‖ ≤ (h:ℝ)*(b+(K:ℝ)*d k) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.coe_nonneg]; exact mul_le_mul_of_nonneg_left hvB h.coe_nonneg
    apply (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl hbv)) hdiff).trans
    change d k + _ + _ ≤ _; apply le_of_eq; ring
  have HF := mesh_bound (d:=d) K.coe_nonneg T.coe_nonneg h.coe_nonneg (by positivity : 0≤2*b) hend
    (hsmall.le.trans (min_le_right ..)) d0 hstep
  intro k hk
  have htK : (k:ℝ)*h ≤ T := by simpa [ht] using (htmem k hk).2
  have hE' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htK K.coe_nonneg)
  have H := (HF k hk).trans_lt ((mul_le_mul (mul_le_mul_of_nonneg_right htK (by positivity : 0≤2*b))
    hE' (Real.exp_nonneg _) (by positivity)).trans_lt (hsmall.trans_le (min_le_left ..)))
  simpa only [d,A,X,τ,microPath,Real.toNNReal_coe] using H

/-- The compact-radius condition in the deterministic defect estimate holds
eventually on every original prepared record. The constant can depend on the
sample and the terminal time, and is independent of N. -/
theorem splitMesh_realized_defect (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (z : PreparedSample n M) {T : ℝ≥0} (hT : 0<T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let A := splitMeshState ν g ε z (T/N)
      |∑ k ∈ Finset.range N, endpointEnergyDefect ν g ε ((T:ℝ)/(2*N)) (A k,A (k+1))| ≤
        C*(T:ℝ)^2/(2*N) := by
  let X := fun t : ℝ≥0 => preparedState ν g ε 0 t z
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).exists_bound_of_continuousOn
    (preparedState_continuous hν hg hε 0 z).continuousOn
  let R := B+1
  let v := fun y : ℝ × Phase n M => verletBack ν g ε y.1 y.2
  have hJ : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  have hv : Continuous v := hJ.comp ((verletStep_joint_continuous ν g ε).comp
    (continuous_fst.prodMk (hJ.comp continuous_snd)))
  obtain ⟨B',hB'⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Phase n M) R)).exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1 ×ˢ closedBall (0 : Phase n M) R) hv.continuousOn
  obtain ⟨C,hC,H⟩ := splitRecord_defect_sum (n:=n) (M:=M) ν g ε (max R B')
  refine ⟨C,hC,?_⟩
  have hf := splitMesh_converges hn hν hg hε z hT (e:=1) zero_lt_one
  have hdiv := (tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const zero_lt_one
  filter_upwards [hf,hdiv,eventually_ge_atTop 1] with N hA hdiv hN
  let a := (T:ℝ)/(2*N)
  let A := splitMeshState ν g ε z (T/N)
  have ha : a ∈ Icc (0:ℝ) 1 := by
    refine ⟨by dsimp [a]; positivity,?_⟩
    have he : a = ((T:ℝ)/N)/2 := by dsimp [a]; ring
    rw [he]; linarith
  have hb (k) (hk : k ≤ N) : ‖A k‖ ≤ R := by
    let t := uniformHeatGrid T N k
    have hend : uniformHeatGrid T N N=T := by
      change (N:ℝ≥0)*(T/N)=T; have h : (N:ℝ≥0)≠0 := by exact_mod_cast (show 0<N from hN).ne'
      field_simp
    have h₁ := hB t ⟨zero_le _,((uniformHeatGrid T N).monotone hk).trans_eq hend⟩
    have h₂ := hA k hk
    change ‖A k-X t‖ < 1 at h₂
    exact (norm_le_norm_add_norm_sub' (A k) (X t)).trans (add_le_add h₁ h₂.le)
  let ab := fun k : ℕ => (verletStep ν g ε a (A k),verletBack ν g ε a (A (k+1)))
  have hrec (k) (hk : k<N) : ‖verletBack ν g ε a (ab k).1‖ ≤ max R B' ∧ ‖(ab k).2‖ ≤ max R B' := by
    refine ⟨?_,?_⟩
    · simpa only [ab,verletBack_apply_step] using (hb k hk.le).trans (le_max_left R B')
    · exact (hB' (a,A (k+1)) ⟨ha,by simpa using hb _ hk⟩).trans (le_max_right R B')
  have h := H hN T ha.2 ab hrec
  simpa only [a,ab,cellEnergyDefect,endpointEnergyDefect,verletBack_apply_step,verletStep_apply_back] using h

theorem splitMesh_defect_tendsto_zero (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (z : PreparedSample n M) {T : ℝ≥0} (hT : 0<T) :
    Tendsto (fun N : ℕ =>
      let A := splitMeshState ν g ε z (T/N)
      ∑ k ∈ Finset.range N, endpointEnergyDefect ν g ε ((T:ℝ)/(2*N)) (A k,A (k+1))) atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := splitMesh_realized_defect hn hν hg hε z hT
  have h := tendsto_const_div_atTop_nhds_zero_nat (C*(T:ℝ)^2/2)
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [H,h.eventually_lt_const he] with N hN heN
  rw [Real.dist_eq,sub_zero]
  apply hN.trans_lt
  convert heN using 1; ring

end
end SlabHeat3D
