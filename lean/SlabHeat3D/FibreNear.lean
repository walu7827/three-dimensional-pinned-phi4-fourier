import SlabHeat3D.FibreComp
import SlabHeat3D.ZeroSample

/-! # M3, Lemma le:return-positive: fibres of small total momentum

Paper (proof of Lemma le:return-positive): "the cross part is a Riemann sum of
a continuous kernel, uniformly in `t` in compact sets and in `p` ... For
`|p|<η` with `η` small and `n` large, continuity and the kernel bound replace
the compression by its `p=0` value up to `δ‖f_p‖`, hence by `𝒜f_p` for large
`H`."

The multiplication `pMul` and the kernel `pQ` of the compression on the fibre
`p` are samples, at the grid points, of continuous functions of the time, of
`wpt p` and of the wave vectors, up to the sampling errors of `gridCube205` and
`sqSym`. Uniform continuity in `wpt p` on `[0,T]` then compares the fibre `p`
with the fibre `0` uniformly in the momenta, and the grid sums give the bound
against the grid norms. At `p=0` the compression integrated up to `T` is the
zero-fibre form, which approaches `⟪g,𝒜f⟫` by `zero_fibre_compare` and
`zeroReturn_tendsto`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

/-! ## Continuum multiplication and kernel on the fibre `a` -/

/-- The phase `e^{itΩ}` on the torus. -/
def ephase (ν t : ℝ) (x : SlabWave) : ℂ := Complex.exp (Complex.I*(t*bareFrequency ν (0,x)))

theorem eSym_ephase (ν t : ℝ) {n M : ℕ} [NeZero M] (k : SlabGrid n M) :
    EulerSum.eSym ν t k=ephase ν t (EulerSum.wpt k) := rfl

theorem ephase_norm (ν t : ℝ) (x : SlabWave) : ‖ephase ν t x‖=1 := by
  rw [ephase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem ephase_joint : Continuous (fun q : ℝ × SlabWave => ephase ν q.1 q.2) := by
  have a : Continuous (fun q : ℝ × SlabWave => bareFrequency ν (0,q.2)) :=
    (EulerSum.omega_cont205 ν).comp continuous_snd
  exact Complex.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_ofReal.comp a)))

/-- The self-convolution of the link `cos(tΩ)/Ω²`. -/
def LL (ν t : ℝ) (z : SlabWave) : ℂ := wconv (linkW ν t) (linkW ν t) z

theorem LL_joint (hν : 0<ν) : Continuous (fun q : ℝ × SlabWave => LL ν q.1 q.2) := by
  let F : ℝ → C(SlabWave,ℂ) := fun t => ⟨linkW ν t,linkW_cont hν t⟩
  exact conv_joint_gen F F (linkW_joint hν) (linkW_joint hν)

/-- The weight `Ω⁻¹` on the torus. -/
def Wf (ν : ℝ) (z : SlabWave) : ℂ := (bareFrequency ν (0,z):ℂ)⁻¹

theorem Wf_cont (hν : 0<ν) : Continuous (Wf ν) :=
  (Complex.continuous_ofReal.comp (EulerSum.omega_cont205 ν)).inv₀ fun z =>
    Complex.ofReal_ne_zero.mpr (bare_frequency_pos hν (0,z)).ne'

theorem Wf_le (hν : 0<ν) (z : SlabWave) : ‖Wf ν z‖ ≤ ν⁻¹ := by
  rw [Wf,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bare_frequency_pos hν (0,z))]
  exact inv_anti₀ hν (frequency_ge hν _)

/-- The continuum multiplication on the fibre `a`. -/
def cMul (ν t : ℝ) (a x : SlabWave) : ℂ :=
  3*(EulerSum.h205 ν t (a-x)*ephase ν t x+EulerSum.h205 ν t x*conj (ephase ν t (a-x)))

/-- The continuum symmetrized kernel on the fibre `a`. -/
def cQ (ν t : ℝ) (a x y : SlabWave) : ℂ :=
  LL ν t (x-y)*(Wf ν y*Wf ν (a-x)*(ephase ν t y*conj (ephase ν t (a-x)))+
    Wf ν x*Wf ν (a-y)*(ephase ν t x*conj (ephase ν t (a-y))))-
  LL ν t (x+y-a)*(Wf ν x*Wf ν y*(ephase ν t x*ephase ν t y)+
    Wf ν (a-x)*Wf ν (a-y)*(conj (ephase ν t (a-x))*conj (ephase ν t (a-y))))

theorem cMul_cont (hν : 0<ν) :
    Continuous (fun q : (ℝ × SlabWave) × SlabWave => cMul ν q.1.1 q.2 q.1.2) := by
  have h := EulerSum.h_cont205 hν
  have e := ephase_joint (ν:=ν)
  have t0 : Continuous (fun q : (ℝ × SlabWave) × SlabWave => q.1.1) := continuous_fst.fst
  have ax : Continuous (fun q : (ℝ × SlabWave) × SlabWave => q.2-q.1.2) := continuous_snd.sub continuous_fst.snd
  have x : Continuous (fun q : (ℝ × SlabWave) × SlabWave => q.1.2) := continuous_fst.snd
  exact continuous_const.mul (((h.comp (t0.prodMk ax)).mul (e.comp (t0.prodMk x))).add
    ((h.comp (t0.prodMk x)).mul (Complex.continuous_conj.comp (e.comp (t0.prodMk ax)))))

local notation "Zq" => (ℝ × (SlabWave × SlabWave)) × SlabWave

theorem cQ_cont (hν : 0<ν) :
    Continuous (fun q : Zq => cQ ν q.1.1 q.2 q.1.2.1 q.1.2.2) := by
  have L := LL_joint hν
  have e := ephase_joint (ν:=ν)
  have W := Wf_cont hν
  have t0 : Continuous (fun q : Zq => q.1.1) := continuous_fst.fst
  have a : Continuous (fun q : Zq => q.2) := continuous_snd
  have x : Continuous (fun q : Zq => q.1.2.1) := continuous_fst.snd.fst
  have y : Continuous (fun q : Zq => q.1.2.2) := continuous_fst.snd.snd
  have E (u : Zq → SlabWave) (hu : Continuous u) : Continuous (fun q : Zq => ephase ν q.1.1 (u q)) :=
    e.comp (t0.prodMk hu)
  have Ec (u : Zq → SlabWave) (hu : Continuous u) : Continuous (fun q : Zq => conj (ephase ν q.1.1 (u q))) :=
    Complex.continuous_conj.comp (E u hu)
  have Lc (u : Zq → SlabWave) (hu : Continuous u) : Continuous (fun q : Zq => LL ν q.1.1 (u q)) := by
    have h0 := L.comp (t0.prodMk hu)
    exact h0
  have Wc (u : Zq → SlabWave) (hu : Continuous u) : Continuous (fun q : Zq => Wf ν (u q)) := W.comp hu
  have ax : Continuous (fun q : Zq => q.2-q.1.2.1) := a.sub x
  have ay : Continuous (fun q : Zq => q.2-q.1.2.2) := a.sub y
  have xy : Continuous (fun q : Zq => q.1.2.1-q.1.2.2) := x.sub y
  have xya : Continuous (fun q : Zq => q.1.2.1+q.1.2.2-q.2) := (x.add y).sub a
  have B1 : Continuous (fun q : Zq => Wf ν q.1.2.2*Wf ν (q.2-q.1.2.1)*
      (ephase ν q.1.1 q.1.2.2*conj (ephase ν q.1.1 (q.2-q.1.2.1)))+
      Wf ν q.1.2.1*Wf ν (q.2-q.1.2.2)*(ephase ν q.1.1 q.1.2.1*conj (ephase ν q.1.1 (q.2-q.1.2.2)))) :=
    (((Wc _ y).mul (Wc _ ax)).mul ((E _ y).mul (Ec _ ax))).add
      (((Wc _ x).mul (Wc _ ay)).mul ((E _ x).mul (Ec _ ay)))
  have B2 : Continuous (fun q : Zq => Wf ν q.1.2.1*Wf ν q.1.2.2*
      (ephase ν q.1.1 q.1.2.1*ephase ν q.1.1 q.1.2.2)+
      Wf ν (q.2-q.1.2.1)*Wf ν (q.2-q.1.2.2)*
        (conj (ephase ν q.1.1 (q.2-q.1.2.1))*conj (ephase ν q.1.1 (q.2-q.1.2.2)))) :=
    (((Wc _ x).mul (Wc _ y)).mul ((E _ x).mul (E _ y))).add
      (((Wc _ ax).mul (Wc _ ay)).mul ((Ec _ ax).mul (Ec _ ay)))
  have T1 : Continuous (fun q : Zq => LL ν q.1.1 (q.1.2.1-q.1.2.2)) := Lc _ xy
  have T2 : Continuous (fun q : Zq => LL ν q.1.1 (q.1.2.1+q.1.2.2-q.2)) := Lc _ xya
  exact (T1.mul B1).sub (T2.mul B2)

/-! ## Sampling -/

section sample
variable {n M : ℕ} [NeZero M]

theorem wpt_zero : EulerSum.wpt (0 : SlabGrid n M)=0 := by
  have := EulerSum.wpt_sub (0 : SlabGrid n M) 0
  rwa [sub_self,sub_self] at this

theorem pMul_sample (t : ℝ) {r : ℝ}
    (hs : ∀ q : SlabGrid n M,‖EulerSum.gridCube205 ν t q-EulerSum.h205 ν t (EulerSum.wpt q)‖ ≤ r)
    (p k : SlabGrid n M) :
    ‖EulerSum.pMul ν t p k-cMul ν t (EulerSum.wpt p) (EulerSum.wpt k)‖ ≤ 6*r := by
  unfold EulerSum.pMul cMul
  rw [eSym_ephase,eSym_ephase,EulerSum.wpt_sub]
  set A := EulerSum.gridCube205 ν t (p-k)-EulerSum.h205 ν t (EulerSum.wpt p-EulerSum.wpt k)
  set B := EulerSum.gridCube205 ν t k-EulerSum.h205 ν t (EulerSum.wpt k)
  have hA : ‖A‖ ≤ r := by simpa [A,EulerSum.wpt_sub] using hs (p-k)
  have e : 3*(EulerSum.gridCube205 ν t (p-k)*ephase ν t (EulerSum.wpt k)+
      EulerSum.gridCube205 ν t k*conj (ephase ν t (EulerSum.wpt p-EulerSum.wpt k)))-
      3*(EulerSum.h205 ν t (EulerSum.wpt p-EulerSum.wpt k)*ephase ν t (EulerSum.wpt k)+
      EulerSum.h205 ν t (EulerSum.wpt k)*conj (ephase ν t (EulerSum.wpt p-EulerSum.wpt k)))=
      3*(A*ephase ν t (EulerSum.wpt k)+B*conj (ephase ν t (EulerSum.wpt p-EulerSum.wpt k))) := by
    simp only [A,B]; ring
  rw [e,norm_mul,Complex.norm_ofNat]
  calc 3*‖A*ephase ν t (EulerSum.wpt k)+B*conj (ephase ν t (EulerSum.wpt p-EulerSum.wpt k))‖
      ≤ 3*(r*1+r*1) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul,ephase_norm]; gcongr
        · rw [norm_mul,Complex.norm_conj,ephase_norm]; gcongr; exact hs k
    _ = 6*r := by ring

theorem bracket_le (hν : 0<ν) (x y u v : SlabWave) (E1 E2 E3 E4 : ℂ) (h1 : ‖E1‖=1) (h2 : ‖E2‖=1)
    (h3 : ‖E3‖=1) (h4 : ‖E4‖=1) :
    ‖Wf ν x*Wf ν y*(E1*E2)+Wf ν u*Wf ν v*(E3*E4)‖ ≤ 2*ν⁻¹^2 := by
  have w (z : SlabWave) := Wf_le hν z
  have hν' : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
  calc _ ≤ ν⁻¹*ν⁻¹*(1*1)+ν⁻¹*ν⁻¹*(1*1) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul,norm_mul,norm_mul,h1,h2]; gcongr <;> exact w _
        · rw [norm_mul,norm_mul,norm_mul,h3,h4]; gcongr <;> exact w _
    _ = 2*ν⁻¹^2 := by ring

theorem pQ_sample (hν : 0<ν) (t : ℝ) {r : ℝ}
    (hs : ∀ q : SlabGrid n M,‖EulerSum.sqSym ν t q-LL ν t (EulerSum.wpt q)‖ ≤ r)
    (p k k' : SlabGrid n M) :
    ‖EulerSum.pQ ν t p k k'-cQ ν t (EulerSum.wpt p) (EulerSum.wpt k) (EulerSum.wpt k')‖ ≤ 4*ν⁻¹^2*r := by
  unfold EulerSum.pQ cQ
  simp only [eSym_ephase,EulerSum.wpt_sub]
  set x := EulerSum.wpt k
  set y := EulerSum.wpt k'
  set a := EulerSum.wpt p
  set B1 := Wf ν y*Wf ν (a-x)*(ephase ν t y*conj (ephase ν t (a-x)))+
    Wf ν x*Wf ν (a-y)*(ephase ν t x*conj (ephase ν t (a-y)))
  set B2 := Wf ν x*Wf ν y*(ephase ν t x*ephase ν t y)+
    Wf ν (a-x)*Wf ν (a-y)*(conj (ephase ν t (a-x))*conj (ephase ν t (a-y)))
  have b1 : ‖B1‖ ≤ 2*ν⁻¹^2 := bracket_le hν _ _ _ _ _ _ _ _ (ephase_norm _ _ _)
    (by rw [Complex.norm_conj,ephase_norm]) (ephase_norm _ _ _) (by rw [Complex.norm_conj,ephase_norm])
  have b2 : ‖B2‖ ≤ 2*ν⁻¹^2 := bracket_le hν _ _ _ _ _ _ _ _ (ephase_norm _ _ _) (ephase_norm _ _ _)
    (by rw [Complex.norm_conj,ephase_norm]) (by rw [Complex.norm_conj,ephase_norm])
  have s1 : ‖EulerSum.sqSym ν t (k-k')-LL ν t (x-y)‖ ≤ r := by
    simpa [x,y,EulerSum.wpt_sub] using hs (k-k')
  have s2 : ‖EulerSum.sqSym ν t (k+k'-p)-LL ν t (x+y-a)‖ ≤ r := by
    simpa [x,y,a,EulerSum.wpt_sub,EulerSum.wpt_add] using hs (k+k'-p)
  have e : EulerSum.sqSym ν t (k-k')*
      ((EulerSum.gridFreq ν k':ℂ)⁻¹*(EulerSum.gridFreq ν (p-k):ℂ)⁻¹*(ephase ν t y*conj (ephase ν t (a-x)))+
        (EulerSum.gridFreq ν k:ℂ)⁻¹*(EulerSum.gridFreq ν (p-k'):ℂ)⁻¹*(ephase ν t x*conj (ephase ν t (a-y))))-
      EulerSum.sqSym ν t (k+k'-p)*((EulerSum.gridFreq ν k:ℂ)⁻¹*(EulerSum.gridFreq ν k':ℂ)⁻¹*
        (ephase ν t x*ephase ν t y)+(EulerSum.gridFreq ν (p-k):ℂ)⁻¹*(EulerSum.gridFreq ν (p-k'):ℂ)⁻¹*
        (conj (ephase ν t (a-x))*conj (ephase ν t (a-y))))-
      (LL ν t (x-y)*B1-LL ν t (x+y-a)*B2)=
      (EulerSum.sqSym ν t (k-k')-LL ν t (x-y))*B1-(EulerSum.sqSym ν t (k+k'-p)-LL ν t (x+y-a))*B2 := by
    simp only [B1,B2,Wf,EulerSum.gridFreq_wpt,EulerSum.wpt_sub,x,y,a]; ring
  rw [e]
  calc _ ≤ r*(2*ν⁻¹^2)+r*(2*ν⁻¹^2) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul s1 b1 (norm_nonneg _) ((norm_nonneg _).trans s1)
        · rw [norm_mul]; exact mul_le_mul s2 b2 (norm_nonneg _) ((norm_nonneg _).trans s2)
    _ = 4*ν⁻¹^2*r := by ring
end sample

/-! ## Fibres near zero -/

/-- **Uniform continuity in the fibre variable**, uniformly on a time window. -/
theorem shift_modulus {X : Type*} [MetricSpace X] [CompactSpace X] {Φ : (ℝ × X) × SlabWave → ℂ}
    (hΦ : Continuous Φ) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ t ∈ Icc 0 T,∀ x a,‖a‖<η → ‖Φ ((t,x),a)-Φ ((t,x),0)‖ ≤ ε := by
  have K : IsCompact ((Icc (0:ℝ) T ×ˢ (univ : Set X)) ×ˢ (univ : Set SlabWave)) :=
    (isCompact_Icc.prod isCompact_univ).prod isCompact_univ
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.1 (K.uniformContinuousOn_of_continuous hΦ.continuousOn) ε hε
  refine ⟨δ,δ0,fun t ht x a ha => ?_⟩
  have d : dist ((t,x),a) ((t,x),(0:SlabWave))<δ := by
    rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)]; exact ha
  rw [← dist_eq_norm]
  exact (hδ _ ⟨⟨ht,mem_univ _⟩,mem_univ _⟩ _ ⟨⟨ht,mem_univ _⟩,mem_univ _⟩ d).le

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem mul_near (hν : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ p : SlabGrid n (m n),‖EulerSum.wpt p‖<η →
      ∀ k,‖EulerSum.pMul ν t p k-EulerSum.pMul ν t 0 k‖ ≤ ε := by
  obtain ⟨η,η0,hη⟩ := shift_modulus (cMul_cont hν) T (ε:=ε/3) (by positivity)
  refine ⟨η,η0,?_⟩
  filter_upwards [EulerSum.sample205 hν hm T (r:=ε/18) (by positivity)] with n hs t ht p hp k
  have s1 := pMul_sample t (hs t ht) p k
  have s0 := pMul_sample t (hs t ht) 0 k
  have c := hη t ht (EulerSum.wpt k) (EulerSum.wpt p) hp
  rw [wpt_zero] at s0
  calc _ = ‖(EulerSum.pMul ν t p k-cMul ν t (EulerSum.wpt p) (EulerSum.wpt k))+
        (cMul ν t (EulerSum.wpt p) (EulerSum.wpt k)-cMul ν t 0 (EulerSum.wpt k))-
        (EulerSum.pMul ν t 0 k-cMul ν t 0 (EulerSum.wpt k))‖ := by ring_nf
    _ ≤ 6*(ε/18)+ε/3+6*(ε/18) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s1 c)) s0)
    _ = ε := by ring

theorem ker_near (hν : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ p : SlabGrid n (m n),‖EulerSum.wpt p‖<η →
      ∀ k k',‖EulerSum.pKer ν t p k k'-EulerSum.pKer ν t 0 k k'‖ ≤ ε := by
  set ε' := ε/(9/2)
  have ε0 : 0<ε' := by positivity
  obtain ⟨η,η0,hη⟩ := shift_modulus (cQ_cont hν) T (ε:=ε'/3) (by positivity)
  refine ⟨η,η0,?_⟩
  have r0 : 0<ε'/3/(4*ν⁻¹^2) := by positivity
  filter_upwards [sqSym_sample hν hm T r0] with n hs t ht p hp k k'
  have s1 := pQ_sample hν t (hs t ht) p k k'
  have s0 := pQ_sample hν t (hs t ht) 0 k k'
  have c := hη t ht (EulerSum.wpt k,EulerSum.wpt k') (EulerSum.wpt p) hp
  rw [wpt_zero] at s0
  have e4 : 4*ν⁻¹^2*(ε'/3/(4*ν⁻¹^2))=ε'/3 := by field_simp
  rw [e4] at s1 s0
  have hq : ‖EulerSum.pQ ν t p k k'-EulerSum.pQ ν t 0 k k'‖ ≤ ε' := by
    calc _ = ‖(EulerSum.pQ ν t p k k'-cQ ν t (EulerSum.wpt p) (EulerSum.wpt k) (EulerSum.wpt k'))+
          (cQ ν t (EulerSum.wpt p) (EulerSum.wpt k) (EulerSum.wpt k')-cQ ν t 0 (EulerSum.wpt k) (EulerSum.wpt k'))-
          (EulerSum.pQ ν t 0 k k'-cQ ν t 0 (EulerSum.wpt k) (EulerSum.wpt k'))‖ := by ring_nf
      _ ≤ ε'/3+ε'/3+ε'/3 :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s1 c)) s0)
      _ = ε' := by ring
  unfold EulerSum.pKer
  rw [← mul_sub,norm_mul]
  calc ‖-(9/2:ℂ)‖*‖EulerSum.pQ ν t p k k'-EulerSum.pQ ν t 0 k k'‖ ≤ 9/2*ε' := by
        rw [norm_neg,show (9/2:ℂ)=((9/2:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
        gcongr
    _ = ε := by simp only [ε']; field_simp

/-! ## The fibre forms against the grid norms -/

section forms
variable {n M : ℕ} [NeZero M]

theorem form_diff (A A' : SlabGrid n M → ℂ) (B B' : SlabGrid n M → SlabGrid n M → ℂ) (g f : SlabGrid n M → ℂ) :
    EulerSum.gridForm A B g f-EulerSum.gridForm A' B' g f=
      EulerSum.gridForm (fun k => A k-A' k) (fun k k' => B k k'-B' k k') g f := by
  unfold EulerSum.gridForm
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

theorem gridForm_le (A : SlabGrid n M → ℂ) (B : SlabGrid n M → SlabGrid n M → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k,‖A k‖ ≤ a) (hB : ∀ k k',‖B k k'‖ ≤ b) (g f : SlabGrid n M → ℂ) :
    ‖EulerSum.gridForm A B g f‖ ≤
      (a+b)*(‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) g‖*‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) f‖) := by
  unfold EulerSum.gridForm
  rw [vol_eq]
  exact ((norm_add_le _ _).trans (add_le_add (mul_diff_le (N₁:=n+1) (N₂:=M) (N₃:=M) g f A ha hA)
    (ker_diff_le (N₁:=n+1) (N₂:=M) (N₃:=M) g f B hb hB))).trans_eq (by ring)

theorem four_vol_norm : ‖4*(slabVolume n M:ℂ)⁻¹‖=4*(slabVolume n M)⁻¹ := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos slab_volume_pos]
  norm_num

theorem cube_t_cont (hν : 0<ν) (k : SlabGrid n M) : Continuous (fun t => EulerSum.gridCube205 ν t k) := by
  unfold EulerSum.gridCube205
  exact continuous_finset_sum _ fun z _ => continuous_const.mul ((line_t_cont hν z).pow 3)

omit [NeZero M] in
theorem eSym_t_cont (ν : ℝ) (k : SlabGrid n M) : Continuous (fun t => EulerSum.eSym ν t k) := by
  unfold EulerSum.eSym
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))

theorem pMul_t_cont (hν : 0<ν) (p k : SlabGrid n M) : Continuous (fun t => EulerSum.pMul ν t p k) := by
  unfold EulerSum.pMul
  exact continuous_const.mul (((cube_t_cont hν _).mul (eSym_t_cont ν _)).add
    ((cube_t_cont hν _).mul (Complex.continuous_conj.comp (eSym_t_cont ν _))))

theorem pKer_t_cont (hν : 0<ν) (p k k' : SlabGrid n M) : Continuous (fun t => EulerSum.pKer ν t p k k') := by
  unfold EulerSum.pKer EulerSum.pQ
  have E (q : SlabGrid n M) := eSym_t_cont ν q
  have Ec (q : SlabGrid n M) := Complex.continuous_conj.comp (eSym_t_cont ν q)
  exact continuous_const.mul (((sqSym_t_cont hν _).mul
    ((continuous_const.mul ((E _).mul (Ec _))).add (continuous_const.mul ((E _).mul (Ec _))))).sub
    ((sqSym_t_cont hν _).mul ((continuous_const.mul ((E _).mul (E _))).add
      (continuous_const.mul ((Ec _).mul (Ec _))))))

theorem comp_t_cont (hν : 0<ν) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    Continuous (fun t => EulerSum.compC ν t p g f) := by
  simp_rw [EulerSum.comp_explicit hν]
  unfold EulerSum.gridForm
  exact continuous_const.mul ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
    continuous_const.mul ((pMul_t_cont hν p k).mul continuous_const))).add
    (continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun k' _ => (pKer_t_cont hν p k k').mul continuous_const)))))
end forms

/-- **On fibres of small total momentum the compression is its value at `p=0`**, uniformly on a
time window, against the grid norms. -/
theorem comp_near (hν : 0<ν) (hm : Tendsto m atTop atTop) (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ p : SlabGrid n (m n),‖EulerSum.wpt p‖<η →
      ∀ g f : SlabGrid n (m n) → ℂ,
        ‖EulerSum.compC ν t p g f-EulerSum.compC ν t 0 g f‖ ≤
          ε*(4*(slabVolume n (m n))⁻¹*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
            ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := by
  obtain ⟨η1,η10,h1⟩ := mul_near hν hm T (ε:=ε/2) (by positivity)
  obtain ⟨η2,η20,h2⟩ := ker_near hν hm T (ε:=ε/2) (by positivity)
  refine ⟨min η1 η2,lt_min η10 η20,?_⟩
  filter_upwards [h1,h2] with n H1 H2 t ht p hp g f
  rw [EulerSum.comp_explicit hν,EulerSum.comp_explicit hν,← mul_sub,form_diff,norm_mul,four_vol_norm]
  have b := gridForm_le _ _ (by positivity) (by positivity)
    (fun k => H1 t ht p (hp.trans_le (min_le_left _ _)) k)
    (fun k k' => H2 t ht p (hp.trans_le (min_le_right _ _)) k k') g f
  have v : 0 ≤ 4*(slabVolume n (m n))⁻¹ := by have := slab_volume_pos (n:=n) (M:=m n); positivity
  calc _ ≤ 4*(slabVolume n (m n))⁻¹*((ε/2+ε/2)*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
        ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := mul_le_mul_of_nonneg_left b v
    _ = _ := by ring

/-- The same comparison integrated up to `T`. -/
theorem comp_int_near (hν : 0<ν) (hm : Tendsto m atTop atTop) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ᶠ n in atTop,∀ p : SlabGrid n (m n),‖EulerSum.wpt p‖<η → ∀ g f : SlabGrid n (m n) → ℂ,
      ‖(∫ t in (0:ℝ)..T,EulerSum.compC ν t p g f)-∫ t in (0:ℝ)..T,EulerSum.compC ν t 0 g f‖ ≤
        ε*(4*(slabVolume n (m n))⁻¹*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
          ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := by
  obtain ⟨η,η0,h⟩ := comp_near hν hm T (ε:=ε/(T+1)) (by positivity)
  refine ⟨η,η0,?_⟩
  filter_upwards [h] with n Hn p hp g f
  set X := 4*(slabVolume n (m n))⁻¹*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
    ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)
  have X0 : 0 ≤ X := by have := slab_volume_pos (n:=n) (M:=m n); positivity
  rw [← intervalIntegral.integral_sub ((comp_t_cont hν p g f).intervalIntegrable 0 T)
    ((comp_t_cont hν 0 g f).intervalIntegrable 0 T)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=ε/(T+1)*X)
    (f:=fun t => EulerSum.compC ν t p g f-EulerSum.compC ν t 0 g f) fun t ht => by
      rw [uIoc_of_le hT] at ht
      exact Hn t ⟨ht.1.le,ht.2⟩ p hp g f
  rw [sub_zero,abs_of_nonneg hT] at this
  refine this.trans ?_
  calc ε/(T+1)*X*T ≤ ε/(T+1)*X*(T+1) := by gcongr; linarith
    _ = ε*X := by field_simp

/-- **At `p=0` the compression integrated up to `T` tends to the collision form** as `T→∞`,
uniformly against the grid norms for all large slabs. -/
theorem zero_collision (hν : 0<ν) (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0<ε) :
    ∃ H₀ ≥ (0:ℝ),∀ T ≥ H₀,∀ᶠ n in atTop,∀ g f : SlabGrid n (m n) → ℂ,
      ‖(∫ t in (0:ℝ)..T,EulerSum.compC ν t 0 g f)-
        4*(slabVolume n (m n):ℂ)⁻¹*⟪cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g,
          bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f)⟫_ℂ‖ ≤
        ε*(4*(slabVolume n (m n))⁻¹*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
          ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 (zeroReturn_tendsto hν) (ε/2) (by positivity)
  refine ⟨max N 0,le_max_right _ _,fun T hT => ?_⟩
  have T0 : 0 ≤ T := (le_max_right _ _).trans hT
  have dT := hN T ((le_max_left _ _).trans hT)
  rw [dist_eq_norm] at dT
  filter_upwards [zero_fibre_compare hν hm T T0 (ε:=ε/2) (by positivity)] with n h g f
  simp_rw [EulerSum.compC_zero hν]
  rw [intervalIntegral.integral_const_mul,← mul_sub,norm_mul,four_vol_norm]
  set G := cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g
  set F := cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f
  set R := ∫ t in (0:ℝ)..T,zeroReturn hν t
  have e : (∫ t in (0:ℝ)..T,EulerSum.zeroGridForm ν t g f)-⟪G,bareCollisionOperator ν hν F⟫_ℂ=
      ((∫ t in (0:ℝ)..T,EulerSum.zeroGridForm ν t g f)-⟪G,R F⟫_ℂ)+⟪G,(R-bareCollisionOperator ν hν) F⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right]; ring
  have b2 : ‖⟪G,(R-bareCollisionOperator ν hν) F⟫_ℂ‖ ≤ ε/2*(‖G‖*‖F‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖G‖*‖(R-bareCollisionOperator ν hν) F‖ ≤ ‖G‖*(‖R-bareCollisionOperator ν hν‖*‖F‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖G‖*(ε/2*‖F‖) := by gcongr
      _ = _ := by ring
  have v : 0 ≤ 4*(slabVolume n (m n))⁻¹ := by have := slab_volume_pos (n:=n) (M:=m n); positivity
  rw [e]
  calc _ ≤ 4*(slabVolume n (m n))⁻¹*(ε/2*(‖G‖*‖F‖)+ε/2*(‖G‖*‖F‖)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h g f) b2)) v
    _ = _ := by ring

/-- **The inner region of le:return-positive**: for every `ε>0` and all large `T`, on fibres of
small total momentum the compression integrated up to `T` is `4/V` times the collision form of the
fibre function as a step function, up to `ε` times the grid norms, for all large slabs. -/
theorem inner_fibre (hν : 0<ν) (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0<ε) :
    ∃ H₀ ≥ (0:ℝ),∀ T ≥ H₀,∃ η>0,∀ᶠ n in atTop,∀ p : SlabGrid n (m n),‖EulerSum.wpt p‖<η →
      ∀ g f : SlabGrid n (m n) → ℂ,
        ‖(∫ t in (0:ℝ)..T,EulerSum.compC ν t p g f)-
          4*(slabVolume n (m n):ℂ)⁻¹*⟪cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g,
            bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f)⟫_ℂ‖ ≤
          ε*(4*(slabVolume n (m n))⁻¹*(‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*
            ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := by
  obtain ⟨H₀,H0,hH⟩ := zero_collision hν hm (ε:=ε/2) (by positivity)
  refine ⟨H₀,H0,fun T hT => ?_⟩
  obtain ⟨η,η0,hη⟩ := comp_int_near hν hm (T:=T) (H0.trans hT) (ε:=ε/2) (by positivity)
  refine ⟨η,η0,?_⟩
  filter_upwards [hH T hT,hη] with n a b p hp g f
  calc _ = ‖((∫ t in (0:ℝ)..T,EulerSum.compC ν t p g f)-∫ t in (0:ℝ)..T,EulerSum.compC ν t 0 g f)+
        ((∫ t in (0:ℝ)..T,EulerSum.compC ν t 0 g f)-4*(slabVolume n (m n):ℂ)⁻¹*
          ⟪cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g,
            bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f)⟫_ℂ)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (b p hp g f) (a g f))
    _ = _ := by ring

end
end SlabHeat3D
