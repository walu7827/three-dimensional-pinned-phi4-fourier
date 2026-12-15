import SlabHeat3D.NullGlobal

/-! # M3, pr:gap null space: the identity for the representative on the surface

The continuous representative satisfies the four-leg identity almost
everywhere on the regular surface, because each leg marginal is dominated
by the wave law; by continuity it holds at every chart point.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

/-- The four-leg defect. -/
def legDefect (G : SlabWave → ℝ) (w : FreeWaves) : ℝ :=
  G w.1+G w.2.1-G w.2.2-G (w.1+w.2.1-w.2.2)

theorem legDefect_cont {G : SlabWave → ℝ} (hG : Continuous G) : Continuous (legDefect G) := by
  unfold legDefect; fun_prop

/-- **The identity passes to any a.e. equal representative.** -/
theorem defect_ae_of_eq (p : 0<ν) {F G : SlabWave → ℝ} (h : F =ᵐ[waveLaw] G)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),legDefect F w=0) :
    ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),legDefect G w=0 := by
  obtain ⟨K,hK⟩ := regular_marginal p
  have leg (i : Fin 4) : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),
      F (collisionWaves w i)=G (collisionWaves w i) := by
    have a : F =ᵐ[ENNReal.ofReal K • waveLaw] G := Measure.ae_smul_measure h _
    have b : F =ᵐ[(regularResonance ν p : Measure FreeWaves).map (fun w => collisionWaves w i)] G :=
      (Measure.AbsolutelyContinuous.mk fun s _ hs => le_antisymm ((hK i s).trans hs.le) (zero_le _)).ae_le a
    exact ae_of_ae_map (collision_leg_cont i).measurable.aemeasurable b
  filter_upwards [hnull,leg 0,leg 1,leg 2,leg 3] with w h h0 h1 h2 h3
  simp only [collisionWaves,Matrix.cons_val] at h0 h1 h2 h3
  simp only [legDefect] at h ⊢
  rw [←h0,←h1,←h2,←h3]; exact h

theorem chartPoint_continuousOn {k : FreeWaves} (C : RegularCollisionChart ν k) :
    ContinuousOn (chartPoint C) {z | ((0:ℝ),z) ∈ C.e.target} := by
  classical
  have c : ContinuousOn (fun z : CollisionBase => graphWave k C.E (C.e.symm (0,z)))
      {z | ((0:ℝ),z) ∈ C.e.target} :=
    (graphWave_continuous k C.E).comp_continuousOn
      (C.e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => hz))
  refine c.congr fun z hz => ?_
  simp only [chartPoint,if_pos (show ((0:ℝ),z) ∈ C.e.target from hz)]

/-- **A continuous function vanishing a.e. on the surface vanishes at every chart point.** -/
theorem zero_at_chart (p : 0<ν) {Φ : FreeWaves → ℝ} (hΦ : Continuous Φ)
    (hae : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),Φ w=0)
    {k : FreeWaves} (C : RegularCollisionChart ν k) {z : CollisionBase}
    (hz : ((0:ℝ),z) ∈ C.e.target) : Φ (chartPoint C z)=0 := by
  classical
  set w₀ := chartPoint C z
  have src : C.e.symm (0,z) ∈ C.e.source := C.e.map_target hz
  have mw : w₀ ∈ collisionPatch C := by
    refine ⟨_,src,?_⟩
    simp only [w₀,chartPoint,if_pos hz]
  have oP : IsOpen (collisionPatch C) := graphWave_open k C.E _ C.e.open_source
  obtain ⟨ε,ε0,hε⟩ := Metric.isOpen_iff.1 oP w₀ mw
  set δ := min (ε/2) π
  have δ0 : 0<δ := lt_min (by linarith) Real.pi_pos
  have δπ : δ ≤ π := min_le_right _ _
  have δε : δ<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK : IsCompact (Metric.closedBall w₀ δ) := Metric.isClosed_closedBall.isCompact
  have sub : Metric.closedBall w₀ δ ⊆ collisionPatch C := (Metric.closedBall_subset_ball δε).trans hε
  have hs : Function.support (cutoff w₀ δ) ⊆ Metric.closedBall w₀ δ := fun w hw =>
    Metric.mem_closedBall.2 (cutoff_support w₀ δ0.le δπ hw).le
  have I := chart_integral_re p C hK sub (cutoff_cont w₀ δ) hs (cutoff_mem w₀ δ)
    (h:=fun w => Φ w^2) (hΦ.pow 2).stronglyMeasurable
  have l0 : ∫ w,cutoff w₀ δ w*Φ w^2 ∂(regularResonance ν p : Measure FreeWaves)=0 :=
    integral_eq_zero_of_ae (hae.mono fun w h => by simp [h])
  rw [l0,mul_zero] at I
  obtain ⟨L,hL,hLt,hsL⟩ := graphTest_support C hK sub hs
  set P := fun z' => collisionGraphTest C (cutoff w₀ δ) (0,z')*Φ (chartPoint C z')^2
  have gc := (collision_graph_test_continuous p C _ (cutoff_cont w₀ δ) hK sub hs).1
  have Pc : Continuous P := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases ty : ((0:ℝ),y) ∈ C.e.target
    · have o : {z' : CollisionBase | ((0:ℝ),z') ∈ C.e.target} ∈ 𝓝 y :=
        (C.e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds ty
      exact ((gc.comp (continuous_const.prodMk continuous_id)).continuousAt.mul
        ((hΦ.continuousAt.comp ((chartPoint_continuousOn C).continuousAt o)).pow 2))
    · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      have : ((fun z' : CollisionBase => ((0:ℝ),z')) ⁻¹' L)ᶜ ∈ 𝓝 y :=
        ((hL.isClosed.preimage (continuous_const.prodMk continuous_id)).isOpen_compl).mem_nhds
          (fun h => ty (hLt h))
      filter_upwards [this] with x hx
      have : collisionGraphTest C (cutoff w₀ δ) (0,x)=0 := not_ne_iff.mp fun h => hx (hsL h)
      simp [P,this]
  have Ps : HasCompactSupport P := by
    refine HasCompactSupport.intro (hL.image continuous_snd) fun y hy => ?_
    by_contra n
    have : collisionGraphTest C (cutoff w₀ δ) (0,y) ≠ 0 := fun h => n (by simp [P,h])
    exact hy ⟨_,hsL this,rfl⟩
  have Pn : 0 ≤ P := fun y => mul_nonneg (graphTest_nonneg C (fun w => (cutoff_mem w₀ δ w).1) _)
    (sq_nonneg _)
  by_contra hne
  have Pz : P z ≠ 0 := by
    simp only [P]
    refine mul_ne_zero ?_ (pow_ne_zero _ hne)
    rw [collisionGraphTest,indicator_of_mem hz]
    have e : graphWave k C.E (C.e.symm (0,z))=w₀ := by simp only [w₀,chartPoint,if_pos hz]
    rw [e]
    exact (div_pos (cutoff_center w₀ δ0 δπ) (abs_pos.2 (C.regular _ src))).ne'
  have := Pc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume) Ps Pn Pz
  linarith

/-- The derivative in the angular chart at `a`. -/
def liftDeriv (Q : SlabWave → ℝ) (a : SlabWave) : RealTriple →L[ℝ] ℝ :=
  fderiv ℝ (fun t => Q (a+torusAngles t)) 0

theorem torusAngles_sub (a b : RealTriple) : torusAngles (a-b)=torusAngles a-torusAngles b := by
  simp [torusAngles]

/-- **The first variation along the exchange surface.** In the chart at the
exchange point `(k,q,k,q)` that moves the first leg by `s d`, the slot leg
moves with velocity `σ' e_j`; every lifted-differentiable function obeying
the four-leg identity on the chart satisfies `(DQ_k-DQ_q)(d-σ' e_j)=0`. -/
theorem curve_relation (p : 0<ν) {k q : SlabWave} {j : Fin 3} (C : RegularCollisionChart ν (k,q,k))
    (eC : C.E=slotThird j) (hc : collisionChart ν (k,q,k) 0=0) (d : RealTriple) :
    ∃ σ' : ℝ,∀ Q : SlabWave → ℝ,(∀ a,DifferentiableAt ℝ (fun t => Q (a+torusAngles t)) 0) →
      (∀ z,((0:ℝ),z) ∈ C.e.target → legDefect Q (chartPoint C z)=0) →
      (liftDeriv Q k-liftDeriv Q q) (d-σ' • ins j (1,(0,0)))=0 := by
  obtain ⟨t0,s0⟩ := chart_center_target C hc
  set e := ins j (1,(0,0))
  let z : ℝ → CollisionBase := fun s => ((0:ℝ × ℝ),(s • d,(0:RealTriple)))
  let path : ℝ → CollisionBox := fun s => ((0:ℝ),z s)
  have p0 : path 0=(0,0) := by simp [path,z]
  have hp : HasDerivAt path ((0:ℝ),((0:ℝ × ℝ),(d,(0:RealTriple)))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • d) d 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const d
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (h1.prodMk (hasDerivAt_const _ _)))
  have sm : DifferentiableAt ℝ C.e.symm (path 0) := by
    rw [p0]; exact (chart_symm_smooth p C t0).differentiableAt (by simp)
  have hs := sm.hasFDerivAt.comp_hasDerivAt 0 hp
  set σ' := (fderiv ℝ C.e.symm (path 0) ((0:ℝ),((0:ℝ × ℝ),(d,(0:RealTriple))))).1
  have hσ : HasDerivAt (fun s => (C.e.symm (path s)).1) σ' 0 := by
    have f := (hasFDerivAt_fst : HasFDerivAt (Prod.fst : CollisionBox → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ CollisionBase) (C.e.symm (path 0)))
    exact f.comp_hasDerivAt 0 hs
  have σ0 : (C.e.symm (path 0)).1=0 := by rw [p0,s0]; rfl
  have evt : ∀ᶠ s in 𝓝 (0:ℝ),path s ∈ C.e.target :=
    hp.continuousAt.preimage_mem_nhds (C.e.open_target.mem_nhds (by rw [p0]; exact t0))
  refine ⟨σ',fun Q hQ hid => ?_⟩
  have tz : torusAngles (0:RealTriple)=0 := by simp [torusAngles]
  have ins0 (σ : ℝ) : ins j (σ,(0:ℝ × ℝ))=σ • e := by
    rw [← map_smul]; congr 1; simp; rfl
  have cp (s : ℝ) (h : path s ∈ C.e.target) :
      legDefect Q (chartPoint C (z s))=Q (k+torusAngles (s • d))+Q q-
        Q (k+torusAngles ((C.e.symm (path s)).1 • e))-
        Q (q+torusAngles (s • d-(C.e.symm (path s)).1 • e)) := by
    rw [chartPoint_third eC h]
    simp only [legDefect,z,tz,add_zero]
    rw [show slotValue C ((0:ℝ × ℝ),(s • d,(0:RealTriple)))=(C.e.symm (path s)).1 from rfl,ins0]
    congr 2
    rw [torusAngles_sub]; abel
  -- derivatives of the four terms
  have h1 : HasDerivAt (fun s : ℝ => s • d) d 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const d
  have h2 : HasDerivAt (fun s => (C.e.symm (path s)).1 • e) (σ' • e) 0 := hσ.smul_const e
  have dA := (hQ k).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have dC := (hQ k).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp [σ0])
  have dD := (hQ q).hasFDerivAt.comp_hasDerivAt_of_eq 0 (h1.sub h2) (by simp [σ0])
  have dE := ((dA.add_const (Q q)).sub dC).sub dD
  have z0 : HasDerivAt (fun s => Q (k+torusAngles (s • d))+Q q-
      Q (k+torusAngles ((C.e.symm (path s)).1 • e))-
      Q (q+torusAngles (s • d-(C.e.symm (path s)).1 • e))) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [evt] with s hs
    rw [←cp s hs]
    exact hid _ hs
  have u := dE.unique z0
  simp only [Function.comp_def] at u
  rw [ContinuousLinearMap.sub_apply,map_sub,map_sub]
  unfold liftDeriv
  rw [map_sub] at u
  linarith

/-- The frequency on the wave torus. -/
def legFreq (ν : ℝ) (a : SlabWave) : ℝ := bareFrequency ν (0,a)

theorem phase_defect (w : FreeWaves) : collisionPhase ν w=legDefect (legFreq ν) w := by
  simp only [collisionPhase,Fin.sum_univ_four,collisionWaves,collisionSigns,waveSign,
    Matrix.cons_val,legDefect,legFreq]
  simp
  ring

theorem legFreq_lift (p : 0<ν) (a : SlabWave) :
    DifferentiableAt ℝ (fun t => legFreq ν (a+torusAngles t)) 0 :=
  (leg_chart_smooth p a).differentiable (by simp) 0

theorem liftDeriv_freq (a : SlabWave) : liftDeriv (legFreq ν) a=legVel ν a := rfl

/-- **Paper: `∇f^♯(k)-∇f^♯(p)` is parallel to `V(k)-V(p)` whenever the latter is nonzero.** -/
theorem exchange_gradient (p : 0<ν) {G : SlabWave → ℝ} (hGc : Continuous G)
    (hGd : ∀ a,DifferentiableAt ℝ (fun t => G (a+torusAngles t)) 0)
    (hae : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),legDefect G w=0)
    {k q : SlabWave} (hV : legVel ν k ≠ legVel ν q) :
    ∃ l : ℝ,liftDeriv G k-liftDeriv G q=l • (legVel ν k-legVel ν q) := by
  have hq : legVel ν ((k,q,k).1+(k,q,k).2.1-(k,q,k).2.2) ≠ legVel ν (k,q,k).2.2 := by
    simp only; rw [show k+q-k=q by abel]; exact hV.symm
  obtain ⟨j,C,eC,-⟩ := chart_third p hq (Metric.ball_mem_nhds (0:WaveOffsets) one_pos)
  have hc : collisionChart ν (k,q,k) 0=0 := by rw [collisionChart_zero]; exact exchange_phase k q
  set e := ins j (1,(0,0))
  have rel (d : RealTriple) := curve_relation p C eC hc d
  choose σ hσ using rel
  have hG (d : RealTriple) := hσ d G hGd fun z hz => zero_at_chart p (legDefect_cont hGc) hae C hz
  have hW (d : RealTriple) := hσ d (legFreq ν) (legFreq_lift p) fun z hz => by
    rw [←phase_defect]; exact chartPoint_phase C hz
  simp only [liftDeriv_freq] at hW
  set ℓ := liftDeriv G k-liftDeriv G q
  set v := legVel ν k-legVel ν q
  have lin (L : RealTriple →L[ℝ] ℝ) (d : RealTriple) (h : L (d-σ d • e)=0) : L d=σ d*L e := by
    rw [map_sub,map_smul,smul_eq_mul] at h; linarith
  have ve : v e ≠ 0 := by
    intro h0
    apply sub_ne_zero.2 hV
    refine ContinuousLinearMap.ext fun d => ?_
    rw [lin v d (hW d),h0,mul_zero]; rfl
  refine ⟨ℓ e/v e,ContinuousLinearMap.ext fun d => ?_⟩
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,lin ℓ d (hG d)]
  have : σ d=v d/v e := by rw [lin v d (hW d)]; field_simp
  rw [this]; field_simp

end
end SlabHeat3D
