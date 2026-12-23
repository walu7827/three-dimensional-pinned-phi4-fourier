import SlabHeat3D.M4RetAccess
import SlabHeat3D.M4DirKernel

/-!
# M4: le:dir-strict and le:dir-access for the return kernel of the slab

directional.tex, eq:dir-J, le:dir-access and le:dir-strict, for the concrete kernel. eq:dir-J is
`\frac{3π}8∑_σ∫δ_{\rm reg}(∑σ_iΩ_i-sΩ(k))/∏Ω_i^2∏a_{σ_i}(k_i)`, `k_3=k-k_1-k_2`; with the symbol read
on the velocity `v_σ(k)=σ∂_1Ω(k)` one has `a_σ(k)=a(σk)` (`a` on unsigned waves), so each resonant
pattern contributes `∫a(σ_1k_1)a(σ_2k_2)a(σ_3k_3)`. In the closed coordinates `y=T_P(k_0,…)` of a
pattern (`k_0+y_1+y_2+y_3=0`, phase signs `ε`, paper legs `k_i=-y_i`, `σ_i=-ε_i`) the read legs are
`σ_ik_i=ε_iy_i`: `(y_1,-y_2,-y_3)`, `(-y_1,y_2,-y_3)`, `(-y_1,-y_2,y_3)` for the three patterns, `y_3`
the dependent wave. The kernel is `μ_k=∑_P(\mathrm{legs}_P)_\#ν^P_k` with the fibre measures `ν^P_k`
([fibreMeasure](SlabHeat3D/M4RetFibre.lean)); `λ(k)=μ_k(K^3)`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate CompactlySupported
variable {ν : ℝ} (p : 0<ν)

theorem hb1 : ¬(true=true ∧ false=true) := by decide
theorem hb2 : ¬(false=true ∧ true=true) := by decide
theorem hb3 : ¬(false=true ∧ false=true) := by decide

/-- The read legs `ε_iy_i` of the three patterns over the outer wave `k_0`. -/
def legs1 (k0 : SlabWave) (x : Inner2) : SlabWave × SlabWave × SlabWave := (x.1,-x.2,-lastWave (k0,x.1,x.2))
def legs2 (k0 : SlabWave) (x : Inner2) : SlabWave × SlabWave × SlabWave := (-x.1,x.2,-lastWave (k0,x.1,x.2))
def legs3 (k0 : SlabWave) (x : Inner2) : SlabWave × SlabWave × SlabWave := (-x.1,-x.2,lastWave (k0,x.1,x.2))

theorem legs1_cont (k0 : SlabWave) : Continuous (legs1 k0) := by unfold legs1; fun_prop
theorem legs2_cont (k0 : SlabWave) : Continuous (legs2 k0) := by unfold legs2; fun_prop
theorem legs3_cont (k0 : SlabWave) : Continuous (legs3 k0) := by unfold legs3; fun_prop

/-- The return kernel `μ_k` on the read legs. -/
def retKernel (k0 : SlabWave) : Measure (SlabWave × SlabWave × SlabWave) :=
  (fibreMeasure p true false hb1 k0).map (legs1 k0)+(fibreMeasure p false true hb2 k0).map (legs2 k0)+
    (fibreMeasure p false false hb3 k0).map (legs3 k0)

instance fibre_finite (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)) (k0 : SlabWave) :
    IsFiniteMeasure (fibreMeasure p b1 b2 hb k0) := by
  unfold fibreMeasure; infer_instance

instance retKernel_finite (k0 : SlabWave) : IsFiniteMeasure (retKernel p k0) := by
  unfold retKernel; infer_instance

/-- The mass of one pattern is the representation of the constant weight. -/
theorem fibre_mass (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)) (k0 : SlabWave) :
    (fibreMeasure p b1 b2 hb k0).real univ=Lrep p b1 b2 hb ⟨fun _ => 1,continuous_const⟩ k0 := by
  rw [← fibre_integral p b1 b2 hb k0 ⟨fun _ => 1,continuous_const⟩]
  simp [measureReal_def]

theorem map_mass {μ : Measure Inner2} {F : Inner2 → SlabWave × SlabWave × SlabWave} (hF : Continuous F) :
    (μ.map F).real univ=μ.real univ := by
  rw [measureReal_def,measureReal_def,Measure.map_apply hF.measurable MeasurableSet.univ,preimage_univ]

/-- `λ(k)=μ_k(K^3)` is the sum of the three representations of the constant weight. -/
theorem retKernel_mass (k0 : SlabWave) :
    (retKernel p k0).real univ=Lrep p true false hb1 ⟨fun _ => 1,continuous_const⟩ k0+
      Lrep p false true hb2 ⟨fun _ => 1,continuous_const⟩ k0+
      Lrep p false false hb3 ⟨fun _ => 1,continuous_const⟩ k0 := by
  rw [retKernel,measureReal_add_apply,measureReal_add_apply,map_mass (legs1_cont k0),
    map_mass (legs2_cont k0),map_mass (legs3_cont k0),fibre_mass,fibre_mass,fibre_mass]

theorem retKernel_mass_bound : ∃ lp : ℝ,∀ k0,(retKernel p k0).real univ ≤ lp := by
  have bd : ∀ (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)),∃ B,∀ k0,
      Lrep p b1 b2 hb ⟨fun _ => 1,continuous_const⟩ k0 ≤ B := fun b1 b2 hb => by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Lrep_spec p b1 b2 hb ⟨fun _ => (1:ℝ),continuous_const⟩).1.continuousOn
    exact ⟨B,fun k0 => (le_abs_self _).trans (hB k0 trivial)⟩
  obtain ⟨B1,h1⟩ := bd true false hb1; obtain ⟨B2,h2⟩ := bd false true hb2
  obtain ⟨B3,h3⟩ := bd false false hb3
  exact ⟨B1+B2+B3,fun k0 => by rw [retKernel_mass]; linarith [h1 k0,h2 k0,h3 k0]⟩

/-- **le:dir-access for the slab kernel.** -/
theorem retKernel_access {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) {b0 : SlabWave}
    (hb0 : 0<ψ (nvel ν b0)) :
    ∃ c>0,∀ k0,c ≤ retJl (retKernel p) (fun k => ψ (nvel ν k)+ψ (-nvel ν k)) k0 := by
  have cA : Continuous (accW ν ψ) := (cψ.comp (nvel_cont p)).add (cψ.comp (nvel_cont p).neg)
  have A0 : ∀ y,0 ≤ accW ν ψ y := fun y => add_nonneg (hψ0 _) (hψ0 _)
  let G : C(Inner2,ℝ) := ⟨fun x => accW ν ψ x.1+accW ν ψ x.2,(cA.comp continuous_fst).add (cA.comp continuous_snd)⟩
  have hrep := Lrep_spec p true false hb1 G
  have pos := access_pos p cψ hψ0 hb0 hrep
  obtain ⟨c,hc,hlow⟩ := access_compact hrep.1 pos
  refine ⟨c,hc,fun k0 => (hlow k0).trans ?_⟩
  rw [← fibre_integral p true false hb1 k0 G]
  have m3 : Continuous fun q : SlabWave × SlabWave × SlabWave => accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 :=
    ((cA.comp continuous_fst).add (cA.comp continuous_snd.fst)).add (cA.comp continuous_snd.snd)
  have i3 : ∀ μ : Measure (SlabWave × SlabWave × SlabWave),IsFiniteMeasure μ →
      Integrable (fun q : SlabWave × SlabWave × SlabWave => accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2) μ :=
    fun μ _ => m3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have n3 : ∀ μ : Measure (SlabWave × SlabWave × SlabWave),
      0 ≤ ∫ q,accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 ∂μ := fun μ =>
    integral_nonneg fun q => add_nonneg (add_nonneg (A0 _) (A0 _)) (A0 _)
  change _ ≤ ∫ q,accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 ∂retKernel p k0
  rw [retKernel,integral_add_measure (i3 _ inferInstance) (i3 _ inferInstance),
    integral_add_measure (i3 _ inferInstance) (i3 _ inferInstance)]
  have h1 : (∫ x,G x ∂fibreMeasure p true false hb1 k0) ≤
      ∫ q,accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 ∂(fibreMeasure p true false hb1 k0).map (legs1 k0) := by
    rw [integral_map (legs1_cont k0).measurable.aemeasurable m3.aestronglyMeasurable]
    refine integral_mono ?_ ?_ fun x => ?_
    · exact G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (m3.comp (legs1_cont k0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · simp only [G,ContinuousMap.coe_mk,legs1,accW_neg]
      have := A0 (lastWave (k0,x.1,x.2))
      linarith
  linarith [n3 ((fibreMeasure p false true hb2 k0).map (legs2 k0)),
    n3 ((fibreMeasure p false false hb3 k0).map (legs3 k0))]

/-- **le:dir-strict on the slab**: for `ψ≥0` continuous, vanishing below `v_*>0`, bounded, and
positive at the normal velocity of some wave, the weight of le:dir-strict exists for the return
kernel of the slab, with `λ(k)=μ_k(K³)`. -/
theorem dir_strict_slab {bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) (hvs : 0<vs)
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    {b0 : SlabWave} (hb0 : 0<ψ (nvel ν b0)) :
    ∃ T0>0,∃ ξ0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ a : ℝ → ℝ → SlabWave → ℝ,(∀ x k,Continuous fun t => a t x k) ∧
      (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+ξ0 ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-ξ0) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
        HasDerivAt (fun y => a t y k) dx x ∧ ∀ b ∈ Icc bm bp,
          -dt+nvel ν k*dx+2*b*(retJ (retKernel p) (a t x) k-(retKernel p k).real univ*a t x k) ≤ -ξ0 := by
  obtain ⟨lp,hlp⟩ := retKernel_mass_bound p
  obtain ⟨c,hc,hlow⟩ := retKernel_access p cψ hψ0 hb0
  exact dir_strict_kernel (retKernel p) (nvel ν) (nvel_cont p).measurable hbm hbmp hvs hlp ψ cψ.measurable
    hψ0 hψs hψb (access_of_lower (retKernel p) (nvel ν) (nvel_cont p).measurable ψ cψ.measurable hψ0 hψb hc hlow)

open private coeff_sym205 from SlabHeat3D.Haar205Even

include p in
theorem hW_one (t : ℝ) (k : SlabWave) : hW ν (fun _ => (1:ℂ)) (fun _ => (1:ℂ)) t k=h205 ν t k := by
  have e : wlink ν (fun _ => (1:ℂ)) t=link205 ν t := funext fun x => by simp [wlink]
  rw [hW,e,triSum,h205,haarCube205]
  rw [← (Equiv.neg RelativeStep).tsum_eq]
  refine tsum_congr fun h => ?_
  simp only [Equiv.neg_apply,neg_neg,(coeff_sym205 p t h).1]
  ring

include p in
theorem LW_one (k : SlabWave) : LW ν (fun _ => (1:ℂ)) (fun _ => (1:ℂ)) k=(loss208 ν k:ℂ) := by
  rw [loss208,loss_time208 p k true,LW]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [oscW,oscillation208,hW_one p]

/-- **`λ(k)=μ_k(K^3)` is the `λ` of le:lambda** (`loss208`): both are continuous representatives of
the constant weight on the three resonant patterns. -/
theorem retKernel_lambda (k0 : SlabWave) : (retKernel p k0).real univ=loss208 ν k0 := by
  rw [retKernel_mass]
  set G1 : C(Inner2,ℝ) := ⟨fun _ => 1,continuous_const⟩
  have r1 := Lrep_spec p true false hb1 G1; have r2 := Lrep_spec p false true hb2 G1
  have r3 := Lrep_spec p false false hb3 G1
  have cl := loss_cont208 p
  have z := zero_of_tests (L:=fun k => Lrep p true false hb1 G1 k+Lrep p false true hb2 G1 k+
      Lrep p false false hb3 G1 k-loss208 ν k) (((r1.1.add r2.1).add r3.1).sub cl) fun f cf => by
    have i : ∀ {L : SlabWave → ℝ},Continuous L → Integrable (fun k => f k*L k) waveLaw := fun hL =>
      (cf.mul hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e : (fun k => f k*(Lrep p true false hb1 G1 k+Lrep p false true hb2 G1 k+
        Lrep p false false hb3 G1 k-loss208 ν k))=fun k => f k*Lrep p true false hb1 G1 k+
        f k*Lrep p false true hb2 G1 k+f k*Lrep p false false hb3 G1 k-f k*loss208 ν k :=
      funext fun k => by ring
    have I12 : Integrable (fun k => f k*Lrep p true false hb1 G1 k+f k*Lrep p false true hb2 G1 k) waveLaw :=
      (i r1.1).add (i r2.1)
    have I123 : Integrable (fun k => f k*Lrep p true false hb1 G1 k+f k*Lrep p false true hb2 G1 k+
        f k*Lrep p false false hb3 G1 k) waveLaw := I12.add (i r3.1)
    rw [e,integral_sub I123 (i cl),integral_add I12 (i r3.1),integral_add (i r1.1) (i r2.1),
      r1.2 f cf,r2.2 f cf,r3.2 f cf]
    have cf' := Complex.continuous_ofReal.comp cf
    have t := LW_test p (g1:=fun _ => (1:ℂ)) (g2:=fun _ => (1:ℂ)) (G1:=1) (G2:=1) continuous_const
      continuous_const zero_le_one zero_le_one (fun _ => by simp) (fun _ => by simp) cf'
    simp only [LW_one p,Function.comp_def,mul_one] at t
    have il : Integrable (fun k => (f k:ℂ)*(loss208 ν k:ℂ)) waveLaw :=
      (cf'.mul (Complex.continuous_ofReal.comp cl)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have el : (∫ k,f k*loss208 ν k ∂waveLaw)=(∫ k,(f k:ℂ)*(loss208 ν k:ℂ) ∂waveLaw).re := by
      calc (∫ k,f k*loss208 ν k ∂waveLaw)=∫ k,((f k:ℂ)*(loss208 ν k:ℂ)).re ∂waveLaw :=
            integral_congr_ae (ae_of_all _ fun k => by simp)
        _=_ := integral_re il
    rw [el,t]
    simp only [RF,G1,ContinuousMap.coe_mk,Complex.ofReal_one,mul_one,patT]
    rw [mul_add,mul_add,Complex.add_re,Complex.add_re,sub_self]
  have := congrFun z k0
  simp only [Pi.zero_apply] at this
  linarith

/-- **le:dir-strict on the slab, with the `λ` of le:lambda.** -/
theorem dir_strict_slab_loss {bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) (hvs : 0<vs)
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    {b0 : SlabWave} (hb0 : 0<ψ (nvel ν b0)) :
    ∃ T0>0,∃ ξ0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ a : ℝ → ℝ → SlabWave → ℝ,(∀ x k,Continuous fun t => a t x k) ∧
      (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+ξ0 ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-ξ0) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
        HasDerivAt (fun y => a t y k) dx x ∧ ∀ b ∈ Icc bm bp,
          -dt+nvel ν k*dx+2*b*(retJ (retKernel p) (a t x) k-loss208 ν k*a t x k) ≤ -ξ0 := by
  simpa only [retKernel_lambda p] using dir_strict_slab p hbm hbmp hvs cψ hψ0 hψs hψb hb0

end
end SlabHeat3D.EulerSum
