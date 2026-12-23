import SlabHeat3D.M4RetFibre

/-!
# M4: le:dir-access, pointwise positivity of the weighted return

directional.tex, proof of le:dir-access: "Choose `p` … with `∇Ω(p)≠∇Ω(k)` … The new legs
`(-p,k,p)` … are resonant, and after fixing the first new leg the gradient in the second is
nonzero. Near this point the resonant set is a regular sheet on which at least one new leg has
weight bounded below … A local smooth positive cutoff projected to the input wave number has a
continuous density that is positive at the point; continuity of the representative and compactness
conclude." This is the chart argument of `local_loss208` with the weight inserted: at the exchange
point `(k,b,k)` the representation of a nonnegative weight `G` with `G(b,-k)>0` is positive.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

variable {G : Inner2 → ℝ} {L : SlabWave → ℝ}

theorem wW_align (F : FreeWaves → ℂ) (k : FreeWaves) :
    wW ν F (invertThird k)=F (invertThird k)*((8/(9*π)*density208 ν k:ℝ):ℂ) := by
  rw [wW_one]
  congr 1
  have e : wW ν (fun _ => (1:ℂ)) (invertThird k)=weight208 ν (fun _ => 1) (invertThird k) := by
    simp only [wW,weight208]
  rw [e,align208,marginal208,density208]
  push_cast
  field_simp

/-- `∫gL\ge\frac13∫g(k_0)G(k_1,-k_2)\,\mathrm{density}\,dρ` for `g,G≥0`. -/
theorem rep_ge (h : IsRep p G L) (cG : Continuous G) (hG : ∀ x,0 ≤ G x) {g : SlabWave → ℝ}
    (cg : Continuous g) (hg : ∀ x,0 ≤ g x) :
    (∫ k,g k.1*G (k.2.1,-k.2.2)*density208 ν k ∂ρ) ≤ 3*∫ k,g k*L k ∂waveLaw := by
  rw [h.2 g cg]
  have hpos : ∀ T : FreeWaves → FreeWaves,0 ≤ (∫ k,wW ν (fun k => (g k.1:ℂ)*(G (k.2.1,k.2.2):ℂ)) (T k) ∂ρ).re := by
    intro T
    have e : (fun k : FreeWaves => (g k.1:ℂ)*(G (k.2.1,k.2.2):ℂ))=fun k => ((g k.1*G (k.2.1,k.2.2) : ℝ):ℂ) :=
      funext fun k => by push_cast; ring
    simp only [e,wW_real]
    rw [integral_complex_ofReal,Complex.ofReal_re]
    exact integral_nonneg fun k => by
      have := hg (T k).1; have := hG ((T k).2.1,(T k).2.2); positivity
  have e1 : (∫ k,wW ν (fun k => (g k.1:ℂ)*(G (k.2.1,k.2.2):ℂ)) (invertThird k) ∂ρ).re=
      8/(9*π)*∫ k,g k.1*G (k.2.1,-k.2.2)*density208 ν k ∂ρ := by
    simp only [wW_align]
    have e2 : ∀ k : FreeWaves,(g (invertThird k).1:ℂ)*(G ((invertThird k).2.1,(invertThird k).2.2):ℂ)*
        ((8/(9*π)*density208 ν k:ℝ):ℂ)=((8/(9*π)*(g k.1*G (k.2.1,-k.2.2)*density208 ν k):ℝ):ℂ) := fun k => by
      simp only [invertThird]; push_cast; ring
    simp only [e2]
    rw [integral_complex_ofReal,Complex.ofReal_re,integral_const_mul]
  have : ((3*(π:ℂ)/8)*RF p (fun k => (g k:ℂ)) (fun x => (G x:ℂ))).re=
      3*π/8*((RF p (fun k => (g k:ℂ)) (fun x => (G x:ℂ))).re) := by
    rw [show (3*(π:ℂ)/8)=((3*π/8:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul]
  rw [this]
  simp only [RF,Complex.add_re,e1]
  have := hpos (fun k => swapIn (invertThird k)); have := hpos (fun k => lastIn (swapIn (invertThird k)))
  have hπ := Real.pi_pos
  set I := ∫ k,g k.1*G (k.2.1,-k.2.2)*density208 ν k ∂ρ
  have key : 3*(3*π/8*(8/(9*π)*I))=I := by field_simp; ring
  nlinarith

/-- **Pointwise positivity at a regular resonant point** (the chart argument of `local_loss208`
with the weight `G` inserted). -/
theorem rep_pos (h : IsRep p G L) (cG : Continuous G) (hG : ∀ x,0 ≤ G x) {k : FreeWaves}
    (q : collisionPhase ν k=0) (r : fderiv ℝ (collisionChart ν k) 0 (0,0,(1,0,0))≠0)
    (hk : 0<G (k.2.1,-k.2.2)) : 0<L k.1 := by
  have L0 : ∀ x,0 ≤ L x := rep_nonneg p h hG
  obtain ⟨C,e⟩ := internal_chart208 p r
  obtain ⟨K,f,i,t,c,s,a,v,z⟩ := weighted_cut208 p C
  set fw : FreeWaves → ℝ := fun w => f w*min (G (w.2.1,-w.2.2)) 1
  have cG' : Continuous fun w : FreeWaves => G (w.2.1,-w.2.2) :=
    cG.comp (continuous_snd.fst.prodMk continuous_snd.snd.neg)
  have cfw : Continuous fw := c.mul (cG'.min continuous_const)
  have sfw : Function.support fw ⊆ K := fun w hw => s (left_ne_zero_of_mul hw)
  have afw : ∀ w,fw w ∈ Set.Icc (0:ℝ) 1 := fun w => by
    have m0 := le_min (hG (w.2.1,-w.2.2)) zero_le_one
    exact ⟨mul_nonneg (a w).1 m0,mul_le_one₀ (a w).2 m0 (min_le_right _ _)⟩
  have vfw : ∀ w,fw w ≤ G (w.2.1,-w.2.2)*density208 ν w := fun w => by
    have m0 := le_min (hG (w.2.1,-w.2.2)) zero_le_one
    calc fw w ≤ density208 ν w*min (G (w.2.1,-w.2.2)) 1 := mul_le_mul_of_nonneg_right (v w) m0
      _ ≤ density208 ν w*G (w.2.1,-w.2.2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (density_pos208 p w).le
      _=_ := mul_comm _ _
  have pfw : 0<fw k := mul_pos z (lt_min hk one_pos)
  obtain ⟨R,d,hR,hd,hball⟩ := graph_ball208 p C q i t cfw sfw pfw
  obtain ⟨U,L',o,u,l,m⟩ := graph_lower208 C e hR hd hball
  have upper : ∀ g : SlabWave → ℝ,Continuous g → (∀ x,g x∈Set.Icc 0 1) →
      (∫⁻ z : CollisionBase,ENNReal.ofReal (collisionGraphTest C (fun w => fw w*g w.1) (0,z))) ≤
        ∫⁻ x,(collisionAngularVolume*ENNReal.ofReal (3*L x))*ENNReal.ofReal (g x) ∂waveLaw := by
    intro g cg eg
    have qq := (regular_resonance_coarea p).2 k C K i (by assumption) (fun w => fw w*g w.1)
      (cfw.mul (cg.comp continuous_fst)) (fun _ hw => sfw (left_ne_zero_of_mul hw))
      (fun w => ⟨mul_nonneg (afw w).1 (eg _).1,mul_le_one₀ (afw w).2 (eg _).1 (eg _).2⟩)
    rw [← qq]
    simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ collision_angular_volume_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
    have g0 : ∀ x,0 ≤ g x := fun x => (eg x).1
    have i1 : Integrable (fun w : FreeWaves => g w.1*G (w.2.1,-w.2.2)*density208 ν w) ρ :=
      ((cg.comp continuous_fst).mul cG' |>.mul (density_cont208 p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun x => g x*L x) waveLaw :=
      (cg.mul h.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc (∫⁻ w,ENNReal.ofReal (fw w*g w.1) ∂ρ) ≤ ∫⁻ w,ENNReal.ofReal (g w.1*G (w.2.1,-w.2.2)*density208 ν w) ∂ρ :=
          lintegral_mono fun w => ENNReal.ofReal_le_ofReal (by
            rw [mul_comm (fw w),mul_assoc]
            exact mul_le_mul_of_nonneg_left (vfw w) (g0 _))
      _=ENNReal.ofReal (∫ w,g w.1*G (w.2.1,-w.2.2)*density208 ν w ∂ρ) :=
          (ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun w => by
            have := g0 w.1; have := hG (w.2.1,-w.2.2); have := (density_pos208 p w).le; positivity)).symm
      _ ≤ ENNReal.ofReal (∫ x,3*(L x*g x) ∂waveLaw) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          refine (rep_ge p h cG hG cg g0).trans_eq ?_
          congr 1; exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      _=∫⁻ x,ENNReal.ofReal (3*(L x*g x)) ∂waveLaw :=
          ofReal_integral_eq_lintegral_ofReal ((i2.const_mul 3).congr (ae_of_all _ fun x => by
            simp only; ring)) (ae_of_all _ fun x => by have := L0 x; have := g0 x; positivity)
      _=∫⁻ x,ENNReal.ofReal (3*L x)*ENNReal.ofReal (g x) ∂waveLaw := by
          congr 1; funext x
          rw [← ENNReal.ofReal_mul (by have := L0 x; positivity),mul_assoc]
  have hH : Continuous fun x => collisionAngularVolume*ENNReal.ofReal (3*L x) :=
    (ENNReal.continuous_const_mul collision_angular_volume_ne_top).comp
      (ENNReal.continuous_ofReal.comp (continuous_const.mul h.1))
  have tl := tested_lower208 o hH (fun g cg j w => (m g cg j w).trans (upper g cg j)) k.1 u
  have hlt := l.trans_le tl
  by_contra hneg
  have : L k.1=0 := le_antisymm (not_lt.mp hneg) (L0 _)
  rw [this,mul_zero,ENNReal.ofReal_zero,mul_zero] at hlt
  exact lt_irrefl _ hlt

open Dispersion
open private speed208 speed_angle208 speed_other208 exchange_deriv208 from SlabHeat3D.Pos208Exchange

/-- The normal velocity `v(k)=∂_{k_n}Ω(k)=\sin k_n/Ω(k)`. -/
def nvel (ν : ℝ) (a : SlabWave) : ℝ := (fourier 1 a.1).im/bareFrequency ν (0,a)

include p in
theorem nvel_cont : Continuous (nvel ν) := by
  have w : Continuous fun a : SlabWave => bareFrequency ν (0,a) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact (Complex.continuous_im.comp ((fourier 1).continuous.comp continuous_fst)).div w
    fun a => (bare_frequency_pos p (0,a)).ne'

include p in
theorem nvel_speed (a : SlabWave) : speed208 ν a=nvel ν a := by
  obtain ⟨z1,h1⟩ := QuotientAddGroup.mk_surjective a.1
  obtain ⟨z2,h2⟩ := QuotientAddGroup.mk_surjective a.2.1
  obtain ⟨z3,h3⟩ := QuotientAddGroup.mk_surjective a.2.2
  have ea : a=torusAngles (z1,z2,z3) := by
    simp only [torusAngles]; exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  rw [ea,speed_angle208 p,nvel,← dispersion_angle]
  congr 1
  show Real.sin z1=(fourier 1 (z1:WaveCircle)).im
  rw [fourier_coe_apply]
  have : (2*(π:ℂ)*Complex.I*((1:ℤ):ℂ)*(z1:ℂ)/((2*π:ℝ):ℂ))=(z1:ℂ)*Complex.I := by
    push_cast; field_simp
  rw [this,Complex.exp_ofReal_mul_I_im]

theorem nvel_neg (a : SlabWave) : nvel ν (-a)=-nvel ν a := by
  have e : bareFrequency ν (0,-a)=bareFrequency ν (0,a) := reverse_frequency ν (0,a)
  have f : fourier 1 (-a.1)=conj (fourier 1 a.1) := by
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective a.1
    rw [← hz,← QuotientAddGroup.mk_neg,fourier_coe_apply,fourier_coe_apply,← Complex.exp_conj]
    congr 1; push_cast; simp [map_mul,map_div₀]
    have : (starRingEnd ℂ) 2=2 := Complex.conj_ofNat 2
    rw [this]
  simp only [nvel,e,Prod.fst_neg,f,Complex.conj_im,neg_div]

/-- The access weight `ψ(v)+ψ(-v)` (even in the wave). -/
def accW (ν : ℝ) (ψ : ℝ → ℝ) (a : SlabWave) : ℝ := ψ (nvel ν a)+ψ (-nvel ν a)

theorem accW_neg (ψ : ℝ → ℝ) (a : SlabWave) : accW ν ψ (-a)=accW ν ψ a := by
  simp only [accW,nvel_neg,neg_neg]; ring

include p in
/-- **le:dir-access, pointwise**: with `ψ≥0` positive at the normal velocity of some wave, the
representation of `ψ̃(k_1)+ψ̃(k_2)` is positive at every outer wave. -/
theorem access_pos {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) {b0 : SlabWave}
    (hb0 : 0<ψ (nvel ν b0)) {L : SlabWave → ℝ}
    (h : IsRep p (fun x => accW ν ψ x.1+accW ν ψ x.2) L) (a : SlabWave) : 0<L a := by
  have cA : Continuous (accW ν ψ) := (cψ.comp (nvel_cont p)).add (cψ.comp (nvel_cont p).neg)
  have A0 : ∀ y,0 ≤ accW ν ψ y := fun y => add_nonneg (hψ0 _) (hψ0 _)
  have cG : Continuous fun x : Inner2 => accW ν ψ x.1+accW ν ψ x.2 :=
    (cA.comp continuous_fst).add (cA.comp continuous_snd)
  have hG : ∀ x : Inner2,0 ≤ accW ν ψ x.1+accW ν ψ x.2 := fun x => add_nonneg (A0 _) (A0 _)
  -- the exchange point `(a,b,a)`
  have key : ∀ b,speed208 ν b ≠ speed208 ν a → 0<accW ν ψ b+accW ν ψ a → 0<L a := by
    intro b hb hpos
    have q : collisionPhase ν (a,b,a)=0 := by
      rw [phase_four]; dsimp only; rw [show a+b-a=b by abel]; ring
    have r : fderiv ℝ (collisionChart ν (a,b,a)) 0 (0,0,(1,0,0))≠0 := by
      rw [exchange_deriv208 p]; exact sub_ne_zero.mpr hb
    have hk : 0<accW ν ψ (a,b,a).2.1+accW ν ψ (-(a,b,a).2.2) := by
      simp only; rw [accW_neg]; exact hpos
    exact rep_pos p h cG hG q r hk
  by_cases ha : 0<accW ν ψ a
  · obtain ⟨b,hb⟩ := speed_other208 p a
    exact key b hb (by linarith [A0 b])
  · have ha0 : accW ν ψ a=0 := le_antisymm (not_lt.mp ha) (A0 a)
    have hva : ψ (nvel ν a)=0 := by
      have := hψ0 (nvel ν a); have := hψ0 (-nvel ν a); simp only [accW] at ha0; linarith
    refine key b0 ?_ (by have : ψ (nvel ν b0) ≤ accW ν ψ b0 := le_add_of_nonneg_right (hψ0 _); linarith)
    rw [nvel_speed p,nvel_speed p]
    intro e; rw [e] at hb0; linarith

end
end SlabHeat3D.EulerSum
