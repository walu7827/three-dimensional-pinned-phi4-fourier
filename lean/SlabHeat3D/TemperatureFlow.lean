import SlabHeat3D.TemperatureTangent

namespace SlabHeat3D
open Set Metric MeasureTheory Filter
open scoped NNReal Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]
abbrev thermalZero (T : ℝ≥0) : Icc (0:ℝ) (T:ℝ) := ⟨0,le_rfl,T.coe_nonneg⟩

def physicalRecord {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) (d : ℝ) : ThermalRecord n M T :=
  ⟨fun t => microPath ν g ε d z t, ((preparedState_continuous hν hg hε d z).comp
    (continuous_real_toNNReal.comp continuous_subtype_val))⟩

private def liftPath {T : ℝ≥0} (X : ThermalRecord n M T) (s : ℝ) :=
  X (projIcc 0 (T:ℝ) T.coe_nonneg s)

omit [NeZero M] in
private theorem lift_cont {T : ℝ≥0} (X : ThermalRecord n M T) : Continuous (liftPath X) :=
  X.continuous.comp continuous_projIcc

private def primitive {T : ℝ≥0} (X : ThermalRecord n M T) : ThermalRecord n M T :=
  ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), liftPath X s,
    (intervalIntegral.continuous_primitive (fun a b => (lift_cont X).intervalIntegrable a b) 0).comp continuous_subtype_val⟩

private def timeIntegral (T : ℝ≥0) : ThermalRecord n M T →ₗ[ℝ] ThermalRecord n M T where
  toFun := primitive
  map_add' X Y := by
    ext t : 1
    exact intervalIntegral.integral_add ((lift_cont X).intervalIntegrable ..) ((lift_cont Y).intervalIntegrable ..)
  map_smul' a X := by
    ext t : 1
    exact intervalIntegral.integral_smul a (liftPath X)

private def driftRecord (ν g ε : ℝ) {T : ℝ≥0} (X : ThermalRecord n M T) : ThermalRecord n M T :=
  ⟨_, (smooth_slabDrift ν g ε).continuous.comp X.continuous⟩

private def driveOf (ν g ε : ℝ) {T : ℝ≥0} (x : Phase n M) (X : ThermalRecord n M T) :=
  X - ContinuousMap.const _ x - timeIntegral T (driftRecord ν g ε X)

private theorem physical_driveOf {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) (d : ℝ) :
    driveOf ν g ε z.1 (physicalRecord hν hg hε T z d) = bathRecord d T z := by
  ext t : 1
  let X := microPath ν g ε d z
  have hr := (preparedState_record hν hg hε d T z).2 t t.2
  change X t = z.1 + (∫ s in (0:ℝ)..(t:ℝ), slabDrift ν g ε (X s)) + _ at hr
  have he : (∫ s in (0:ℝ)..(t:ℝ), liftPath (driftRecord ν g ε (physicalRecord hν hg hε T z d)) s) =
      ∫ s in (0:ℝ)..(t:ℝ), slabDrift ν g ε (X s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    simp only [liftPath,projIcc_of_mem _ (show s ∈ Icc 0 (T:ℝ) from ⟨hs.1,hs.2.trans t.2.2⟩)]
    rfl
  change X t-z.1-(∫ s in (0:ℝ)..(t:ℝ), _) = _
  rw [he,hr]
  change z.1+_+(actualDrive d z t-actualDrive d z 0)-z.1-_ = actualDrive d z t-actualDrive d z 0
  abel

private def localFlow (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) (T : ℝ≥0) (x : Phase n M)
    (v : ThermalRecord n M T) := cutoffFlow c ν g ε T.coe_nonneg (x,v)

private theorem localFlow_lip (c : ContDiffBump (0 : Phase n M)) (ν g ε : ℝ) (T : ℝ≥0) (x : Phase n M) :
    ∃ L : ℝ≥0, LipschitzWith L (localFlow c ν g ε T x) := by
  obtain ⟨L,hL⟩ := cutoffFlow_lipschitz c ν g ε T.coe_nonneg
  exact ⟨L,fun v w => by simpa only [localFlow,Prod.edist_eq,edist_self,zero_le,max_eq_right] using hL (x,v) (x,w)⟩

/-- On its inner ball the globally Lipschitz cutoff flow inverts the integrated
original drift residual exactly, for every continuous candidate record. -/
private theorem flow_driveOf {c : ContDiffBump (0 : Phase n M)} (ν g ε : ℝ) {T : ℝ≥0} {x : Phase n M}
    (X : ThermalRecord n M T) (hx : X (thermalZero T)=x) (hb : ‖X‖ ≤ c.rIn) :
    localFlow c ν g ε T x (driveOf ν g ε x X) = X := by
  let V := driveOf ν g ε x X
  have hV0 : V (thermalZero T)=0 := by
    change X (thermalZero T)-x-(∫ s in (0:ℝ)..0, _) = 0
    rw [hx,sub_self,intervalIntegral.integral_same,sub_zero]
  have hrec : IsRecord (cutSlabDrift c ν g ε) (liftPath V) x T (liftPath X) := by
    refine ⟨(lift_cont X).continuousOn,?_⟩
    intro t ht
    have he : (∫ s in (0:ℝ)..t, cutSlabDrift c ν g ε (liftPath X s)) =
        ∫ s in (0:ℝ)..t, liftPath (driftRecord ν g ε X) s := by
      apply intervalIntegral.integral_congr
      intro s _
      have hm : liftPath X s ∈ closedBall 0 c.rIn := by
        rw [mem_closedBall,dist_zero_right]
        exact (X.norm_coe_le_norm _).trans hb
      change c (liftPath X s) • slabDrift ν g ε (liftPath X s) = slabDrift ν g ε (liftPath X s)
      rw [c.one_of_mem_closedBall hm,one_smul]
    rw [he]
    simp only [liftPath,projIcc_of_mem _ ht,projIcc_of_mem _ (thermalZero T).property]
    change X ⟨t,ht⟩ = x+_+(V ⟨t,ht⟩-V (thermalZero T))
    rw [hV0,sub_zero]
    change X ⟨t,ht⟩ = x+(∫ s in (0:ℝ)..t, liftPath (driftRecord ν g ε X) s)+(X ⟨t,ht⟩-x-(∫ s in (0:ℝ)..t, liftPath (driftRecord ν g ε X) s))
    abel
  have h := (cutoffFlow_spec c ν g ε T.coe_nonneg (x,V)).eqOn
    ((cutSlabDrift_smooth c ν g ε).of_le (by simp)) (lift_cont V) hrec
  ext t : 1
  simpa only [liftPath,projIcc_of_mem _ t.property] using h t.property

private theorem localFlow_physical {c : ContDiffBump (0 : Phase n M)} {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (T : ℝ≥0) (z : PreparedSample n M) (d : ℝ)
    (hb : ‖localFlow c ν g ε T z.1 (bathRecord d T z)‖ ≤ c.rIn) :
    localFlow c ν g ε T z.1 (bathRecord d T z) = physicalRecord hν hg hε T z d := by
  let W := bathRecord d T z
  let X := localFlow c ν g ε T z.1 W
  have hr := cutoffFlow_spec c ν g ε T.coe_nonneg (z.1,W)
  have hstay (u : ℝ) (_ : u ∈ Icc 0 (T:ℝ)) : liftPath X u ∈ closedBall 0 c.rIn := by
    rw [mem_closedBall,dist_zero_right]
    exact (X.norm_coe_le_norm _).trans hb
  have ho := cutoff_original_on_prefix hr le_rfl hstay
  have hrec : IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T (liftPath X) := by
    refine ⟨ho.1,?_⟩
    intro t ht
    have h := ho.2 t ht
    change liftPath X t = z.1+_+(liftPath W t-liftPath W 0) at h
    have he : liftPath W t-liftPath W 0 = actualDrive d z t-actualDrive d z 0 := by
      simp [liftPath,W,bathRecord,projIcc_of_mem _ ht]
    rwa [he] at h
  have eq := preparedState_unique hν hg hε d T z hrec
  ext t : 1
  simpa only [liftPath,projIcc_of_mem _ t.property] using eq t.property

private theorem recover_derivative {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) (Y : ThermalRecord n M T) (hY : Y (thermalZero T)=0)
    (hV : HasDerivAt
      (fun a : ℝ => driveOf ν g ε z.1 (physicalRecord hν hg hε T z 0+a • Y)) (tangentRecord T z) 0) :
    HasDerivAt (physicalRecord hν hg hε T z) Y 0 := by
  let X := physicalRecord hν hg hε T z
  let U := fun d => bathRecord d T z
  let C := fun a : ℝ => X 0 + a • Y
  let V := fun a => driveOf ν g ε z.1 (C a)
  have h0 : V 0 = U 0 := by simpa [V,C,X,U] using physical_driveOf hν hg hε T z 0
  have hx : X 0 (thermalZero T)=z.1 := by simpa [X,physicalRecord,microPath,thermalZero] using preparedState_zero hν hg hε 0 z
  let c : ContDiffBump (0:Phase n M) :=
    {rIn:=‖X 0‖+1, rOut:=‖X 0‖+2, rIn_pos:=by positivity, rIn_lt_rOut:=by linarith}
  let F := localFlow c ν g ε T z.1
  obtain ⟨L,hL⟩ := localFlow_lip c ν g ε T z.1
  have hbase : F (U 0) = X 0 := by
    change F (bathRecord 0 T z) = X 0
    rw [←physical_driveOf hν hg hε T z 0]
    exact flow_driveOf ν g ε _ hx (by change ‖X 0‖ ≤ ‖X 0‖+1; linarith)
  have hU := bathRecord_hasDerivAt T z
  have hF : ContinuousAt (fun a => F (U a)) 0 := hL.continuous.continuousAt.comp hU.continuousAt
  have hC : Continuous C := continuous_const.add (continuous_id.smul continuous_const)
  have he1 : ∀ᶠ a in 𝓝 (0:ℝ), ‖F (U a)‖ < c.rIn := hF.norm.eventually_lt continuousAt_const (by
    rw [hbase]; change ‖X 0‖ < ‖X 0‖+1; linarith)
  have he2 : ∀ᶠ a in 𝓝 (0:ℝ), ‖C a‖ < c.rIn := hC.continuousAt.norm.eventually_lt continuousAt_const (by
    change ‖X 0 + (0:ℝ) • Y‖ < ‖X 0‖+1; simp)
  have hsmall : (fun a => U a-V a) =o[𝓝 0] (fun a : ℝ => a) := by
    have h := hasDerivAt_iff_isLittleO.mp (hU.sub hV)
    change (fun a => (U a-V a)-(U 0-V 0)-(a-0) • (tangentRecord T z-tangentRecord T z)) =o[𝓝 0] _ at h
    simpa only [h0,sub_self,sub_zero,smul_zero] using h
  have hbig : (fun a => X a-X 0-a • Y) =O[𝓝 0] (fun a => U a-V a) := by
    apply Asymptotics.IsBigO.of_bound (L:ℝ)
    filter_upwards [he1,he2] with a ha hb
    have h1 : F (U a) = X a := localFlow_physical hν hg hε T z a ha.le
    have h2 : F (V a) = C a := flow_driveOf ν g ε _ (by change X 0 _+a • Y _=z.1; rw [hx,hY,smul_zero,add_zero]) hb.le
    have h := hL.dist_le_mul (U a) (V a)
    change dist (F (U a)) (F (V a)) ≤ _ at h
    rw [h1,h2,dist_eq_norm,dist_eq_norm] at h
    simpa only [C,sub_add_eq_sub_sub] using h
  exact hasDerivAt_iff_isLittleO.mpr (by simpa only [sub_zero] using hbig.trans_isLittleO hsmall)

private theorem genuine_variation {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) (Y : ThermalRecord n M T)
    (hy : ∀ t : Icc 0 (T:ℝ), Y t = bathTangent z t +
      ∫ s in (0:ℝ)..(t:ℝ), fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z s) (liftPath Y s)) :
    HasDerivAt (physicalRecord hν hg hε T z) Y 0 := by
  let X := physicalRecord hν hg hε T z 0
  let A : ThermalRecord n M T := ⟨fun s => fderiv ℝ (slabDrift ν g ε) (X s) (Y s),
    (((smooth_slabDrift ν g ε).fderiv_right (m:=∞) (by simp)).continuous.comp X.continuous).clm_apply Y.continuous⟩
  let Q : ThermalRecord n M T := ⟨fun s => (0,fun i => -3*ε*(X s).1 i*((Y s).1 i)^2),by
    apply continuous_const.prodMk; apply continuous_pi; intro i
    exact ((continuous_const.mul ((continuous_apply i).comp X.continuous.fst)).mul
      (((continuous_apply i).comp Y.continuous.fst).pow 2))⟩
  let P : ThermalRecord n M T := ⟨fun s => (0,fun i => -ε*((Y s).1 i)^3),by
    apply continuous_const.prodMk; apply continuous_pi; intro i
    exact continuous_const.mul (((continuous_apply i).comp Y.continuous.fst).pow 3)⟩
  have hy0 := hy (thermalZero T)
  have hY0 : Y (thermalZero T)=0 := by simpa [thermalZero,bathTangent] using hy0
  apply recover_derivative hν hg hε T z Y hY0
  have de (a : ℝ) : driftRecord ν g ε (X+a • Y) = driftRecord ν g ε X + a • A + a^2 • Q + a^3 • P := by
    ext t : 1
    exact slabDrift_add_tangent ν g ε a (X t) (Y t)
  have hlin : Y-timeIntegral T A = tangentRecord T z := by
    ext t : 1
    have he : (∫ s in (0:ℝ)..(t:ℝ), liftPath A s) =
        ∫ s in (0:ℝ)..(t:ℝ), fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z s) (liftPath Y s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.2.1] at hs
      simp only [liftPath,projIcc_of_mem _ (show s ∈ Icc 0 (T:ℝ) from ⟨hs.1,hs.2.trans t.2.2⟩)]
      rfl
    change Y t-(∫ s in (0:ℝ)..(t:ℝ), liftPath A s)=bathTangent z t
    rw [he,hy t,add_sub_cancel_right]
  have pol : (fun a : ℝ => driveOf ν g ε z.1 (X+a • Y)) = fun a =>
      driveOf ν g ε z.1 X + a • tangentRecord T z - a^2 • timeIntegral T Q - a^3 • timeIntegral T P := by
    funext a
    simp only [driveOf,de,map_add,map_smul,←hlin,smul_sub]
    abel
  change HasDerivAt (fun a : ℝ => driveOf ν g ε z.1 (X+a • Y)) _ 0
  rw [pol]
  have h := (((((hasDerivAt_id' (0:ℝ)).smul_const (tangentRecord T z)).const_add
    (driveOf ν g ε z.1 X)).sub (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (timeIntegral T Q))).sub
    (((hasDerivAt_id' (0:ℝ)).pow 3).smul_const (timeIntegral T P)))
  simpa using h

/-- For each prepared sample and finite horizon the *original*, untruncated phase
path has a temperature derivative in the uniform path norm. Its growth is
controlled by the square root of the maximum of the original path energy. -/
theorem physicalRecord_hasDerivAt {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ Y : ThermalRecord n M T, HasDerivAt (physicalRecord hν hg hε T z) Y 0 ∧
      (∀ t : Icc 0 (T:ℝ), Y t = bathTangent z t + ∫ s in (0:ℝ)..(t:ℝ),
        fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z s) (Y (projIcc 0 (T:ℝ) T.coe_nonneg s))) ∧
      ∀ t : Icc 0 (T:ℝ), ‖Y t‖ ≤ ‖tangentRecord T z‖*Real.exp
        ((1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*Real.sqrt
          ‖(⟨fun s => energy ν g ε (physicalRecord hν hg hε T z 0 s),
            (smooth_energy ν g ε).continuous.comp (physicalRecord hν hg hε T z 0).continuous⟩ :
              C(Icc (0:ℝ) (T:ℝ),ℝ))‖)*(t:ℝ)) := by
  let H : C(Icc (0:ℝ) (T:ℝ),ℝ) := ⟨_,(smooth_energy ν g ε).continuous.comp (physicalRecord hν hg hε T z 0).continuous⟩
  obtain ⟨y,hc,hy,hb⟩ := physical_linearized_temperature hν hg hε T z (R:=‖H‖)
    (norm_nonneg (tangentRecord T z)) (fun t ht => (le_abs_self _).trans (H.norm_coe_le_norm ⟨t,ht⟩))
    (fun t ht => (tangentRecord T z).norm_coe_le_norm ⟨t,ht⟩)
  let Y : ThermalRecord n M T := ⟨_,continuousOn_iff_continuous_restrict.mp hc⟩
  have eq (t : Icc 0 (T:ℝ)) : Y t = bathTangent z t +
      ∫ s in (0:ℝ)..(t:ℝ), fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z s) (liftPath Y s) := by
    apply (hy t t.property).trans
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    simp only [liftPath,projIcc_of_mem _ (show s ∈ Icc 0 (T:ℝ) from ⟨hs.1,hs.2.trans t.2.2⟩)]
    rfl
  exact ⟨Y,genuine_variation hν hg hε T z Y eq,eq,fun t => hb t t.property⟩

end
end SlabHeat3D
