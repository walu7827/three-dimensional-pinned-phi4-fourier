import SlabHeat3D.M4RetTime

/-!
# M4: the weighted return, representations on the fibre

dressed.tex, le:lambda ("the continuous representative"), and directional.tex after eq:dir-J
("since the measure is nonnegative with mass `λ(k)`"). For a real continuous weight `G` on the two
free inner waves, a *representation* is a continuous function `L` of the outer wave whose integral
against every continuous test is the regular resonance measure with weight `G/∏Ω²` on the three
resonant patterns. Representations are unique, linear and positive; product weights `g_1⊗g_2` are
represented by `Re L_W` ([LW_test](SlabHeat3D/M4RetTime.lean)).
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
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)

/-- The free inner waves. -/
abbrev Inner2 := SlabWave × SlabWave

/-- The resonant side: `∑_{three patterns}∫f(k_0)G/∏Ω²dρ`. -/
def RF (f : SlabWave → ℂ) (G : Inner2 → ℂ) : ℂ :=
  (∫ k,wW ν (fun k => f k.1*G (k.2.1,k.2.2)) (invertThird k) ∂ρ)+
  (∫ k,wW ν (fun k => f k.1*G (k.2.1,k.2.2)) (swapIn (invertThird k)) ∂ρ)+
  ∫ k,wW ν (fun k => f k.1*G (k.2.1,k.2.2)) (lastIn (swapIn (invertThird k))) ∂ρ

/-- `L` represents `G`. -/
def IsRep (G : Inner2 → ℝ) (L : SlabWave → ℝ) : Prop :=
  Continuous L ∧ ∀ f : SlabWave → ℝ,Continuous f →
    ∫ k,f k*L k ∂waveLaw=((3*(π:ℂ)/8)*RF p (fun k => (f k:ℂ)) (fun x => (G x:ℂ))).re

instance waveLawOpenPos' : (waveLaw : Measure SlabWave).IsOpenPosMeasure := by
  unfold waveLaw waveHaar; infer_instance

theorem integrableρ {h : FreeWaves → ℂ} (hc : Continuous h) : Integrable h ρ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem T_cont1 : Continuous invertThird := by unfold invertThird; fun_prop
theorem T_cont2 : Continuous fun k => swapIn (invertThird k) := by unfold swapIn invertThird; fun_prop
theorem T_cont3 : Continuous fun k => lastIn (swapIn (invertThird k)) := by
  unfold lastIn swapIn invertThird; fun_prop

theorem wW_add (F F' : FreeWaves → ℂ) (k : FreeWaves) : wW ν (fun k => F k+F' k) k=wW ν F k+wW ν F' k := by
  simp only [wW,add_div]

theorem wW_smul (c : ℂ) (F : FreeWaves → ℂ) (k : FreeWaves) : wW ν (fun k => c*F k) k=c*wW ν F k := by
  simp only [wW,mul_div_assoc]

include p in
theorem wWc {f : SlabWave → ℂ} {G : Inner2 → ℂ} (cf : Continuous f) (cG : Continuous G) :
    Continuous (wW ν (fun k : FreeWaves => f k.1*G (k.2.1,k.2.2))) :=
  wW_cont p ((cf.comp continuous_fst).mul (cG.comp (continuous_snd.fst.prodMk continuous_snd.snd)))

include p in
theorem RF_add {f : SlabWave → ℂ} {G G' : Inner2 → ℂ} (cf : Continuous f) (cG : Continuous G)
    (cG' : Continuous G') : RF p f (fun x => G x+G' x)=RF p f G+RF p f G' := by
  have a := wWc p cf cG; have b := wWc p cf cG'
  have e : (fun k : FreeWaves => f k.1*(G (k.2.1,k.2.2)+G' (k.2.1,k.2.2)))=
      fun k => f k.1*G (k.2.1,k.2.2)+f k.1*G' (k.2.1,k.2.2) := funext fun k => by ring
  have i1 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G (k.2.1,k.2.2)) (invertThird k)) ρ :=
    integrableρ p (a.comp T_cont1)
  have j1 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G' (k.2.1,k.2.2)) (invertThird k)) ρ :=
    integrableρ p (b.comp T_cont1)
  have i2 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G (k.2.1,k.2.2)) (swapIn (invertThird k))) ρ :=
    integrableρ p (a.comp T_cont2)
  have j2 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G' (k.2.1,k.2.2)) (swapIn (invertThird k))) ρ :=
    integrableρ p (b.comp T_cont2)
  have i3 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G (k.2.1,k.2.2))
    (lastIn (swapIn (invertThird k)))) ρ := integrableρ p (a.comp T_cont3)
  have j3 : Integrable (fun k => wW ν (fun k : FreeWaves => f k.1*G' (k.2.1,k.2.2))
    (lastIn (swapIn (invertThird k)))) ρ := integrableρ p (b.comp T_cont3)
  simp only [RF,e,wW_add]
  rw [integral_add i1 j1,integral_add i2 j2,integral_add i3 j3]
  ring

theorem RF_smul (f : SlabWave → ℂ) (G : Inner2 → ℂ) (c : ℂ) :
    RF p f (fun x => c*G x)=c*RF p f G := by
  have e : (fun k : FreeWaves => f k.1*(c*G (k.2.1,k.2.2)))=fun k => c*(f k.1*G (k.2.1,k.2.2)) :=
    funext fun k => by ring
  simp only [RF,e,wW_smul,integral_const_mul]
  ring

/-- The weight is real and nonnegative for nonnegative `f`,`G`. -/
theorem wW_real (F : FreeWaves → ℝ) (k : FreeWaves) :
    wW ν (fun k => (F k:ℂ)) k=((F k/(ω k.2.1^2*ω k.2.2^2*ω (lastWave k)^2):ℝ):ℂ) := by
  simp only [wW]; push_cast; ring

theorem RF_re_nonneg {f : SlabWave → ℝ} {G : Inner2 → ℝ} (hf : ∀ k,0 ≤ f k) (hG : ∀ x,0 ≤ G x) :
    0 ≤ ((3*(π:ℂ)/8)*RF p (fun k => (f k:ℂ)) (fun x => (G x:ℂ))).re := by
  have e : (fun k : FreeWaves => (f k.1:ℂ)*(G (k.2.1,k.2.2):ℂ))=fun k => ((f k.1*G (k.2.1,k.2.2) : ℝ):ℂ) :=
    funext fun k => by push_cast; ring
  have hpos : ∀ k : FreeWaves,0 ≤ f k.1*G (k.2.1,k.2.2)/(ω k.2.1^2*ω k.2.2^2*ω (lastWave k)^2) :=
    fun k => by have := hf k.1; have := hG (k.2.1,k.2.2); positivity
  have h1 : ∀ T : FreeWaves → FreeWaves,0 ≤ (∫ k,wW ν (fun k => (f k.1:ℂ)*(G (k.2.1,k.2.2):ℂ)) (T k) ∂ρ).re := by
    intro T
    simp only [e,wW_real]
    rw [integral_complex_ofReal,Complex.ofReal_re]
    exact integral_nonneg fun k => hpos (T k)
  have : ((3*(π:ℂ)/8)*RF p (fun k => (f k:ℂ)) (fun x => (G x:ℂ))).re=
      3*π/8*((RF p (fun k => (f k:ℂ)) (fun x => (G x:ℂ))).re) := by
    rw [show (3*(π:ℂ)/8)=((3*π/8:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul]
  rw [this]
  refine mul_nonneg (by positivity) ?_
  simp only [RF,Complex.add_re]
  have := h1 invertThird; have := h1 (fun k => swapIn (invertThird k))
  have := h1 (fun k => lastIn (swapIn (invertThird k)))
  linarith

variable {G G' : Inner2 → ℝ} {L L' : SlabWave → ℝ}

/-- **Uniqueness**: a continuous function with zero integral against every continuous test vanishes. -/
theorem zero_of_tests {L : SlabWave → ℝ} (hL : Continuous L) (h : ∀ f : SlabWave → ℝ,Continuous f →
    ∫ k,f k*L k ∂waveLaw=0) : L=0 := by
  funext x
  by_contra hx
  have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=waveLaw)
    (f:=fun k => L k*L k) (hL.mul hL) (HasCompactSupport.of_compactSpace _)
    (fun k => mul_self_nonneg (L k)) (x:=x) (mul_self_ne_zero.mpr hx)
  rw [h L hL] at hpos
  exact lt_irrefl _ hpos

theorem rep_unique (h : IsRep p G L) (h' : IsRep p G L') : L=L' := by
  have := zero_of_tests (h.1.sub h'.1) fun f cf => by
    have i : Integrable (fun k => f k*L k) waveLaw :=
      (cf.mul h.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i' : Integrable (fun k => f k*L' k) waveLaw :=
      (cf.mul h'.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub i i',h.2 f cf,h'.2 f cf,sub_self]
  exact sub_eq_zero.mp this

include p in
theorem rep_add (cG : Continuous G) (cG' : Continuous G') (h : IsRep p G L) (h' : IsRep p G' L') :
    IsRep p (fun x => G x+G' x) (fun k => L k+L' k) := by
  refine ⟨h.1.add h'.1,fun f cf => ?_⟩
  have i : Integrable (fun k => f k*L k) waveLaw :=
    (cf.mul h.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i' : Integrable (fun k => f k*L' k) waveLaw :=
    (cf.mul h'.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mul_add]
  rw [integral_add i i',h.2 f cf,h'.2 f cf]
  have e : (fun x => ((G x+G' x:ℝ):ℂ))=fun x => (G x:ℂ)+(G' x:ℂ) := funext fun x => by push_cast; rfl
  have ra := RF_add p (f:=fun k => (f k:ℂ)) (G:=fun x => (G x:ℂ)) (G':=fun x => (G' x:ℂ))
    (Complex.continuous_ofReal.comp cf) (Complex.continuous_ofReal.comp cG) (Complex.continuous_ofReal.comp cG')
  rw [e,ra,mul_add,Complex.add_re]

theorem rep_smul (c : ℝ) (h : IsRep p G L) : IsRep p (fun x => c*G x) (fun k => c*L k) := by
  refine ⟨continuous_const.mul h.1,fun f cf => ?_⟩
  have e : (fun k => f k*(c*L k))=fun k => c*(f k*L k) := funext fun k => by ring
  rw [e,integral_const_mul,h.2 f cf]
  have e2 : (fun x => ((c*G x:ℝ):ℂ))=fun x => (c:ℂ)*(G x:ℂ) := funext fun x => by push_cast; rfl
  rw [e2,RF_smul,mul_left_comm,Complex.re_ofReal_mul]

/-- **Positivity of representations.** -/
theorem rep_nonneg (h : IsRep p G L) (hG : ∀ x,0 ≤ G x) (k0 : SlabWave) : 0 ≤ L k0 := by
  by_contra hk
  push Not at hk
  -- a bump at `k0` supported where `L<0`
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt h.1 continuous_const) k0 hk
  set f : SlabWave → ℝ := fun k => max 0 (r-dist k k0)
  have cf : Continuous f := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hf0 : ∀ k,0 ≤ f k := fun k => le_max_left _ _
  have hint := h.2 f cf
  have hnn := RF_re_nonneg p hf0 hG
  have hneg : 0<∫ k,-(f k*L k) ∂waveLaw := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (cf.mul h.1).neg
      (HasCompactSupport.of_compactSpace _) (fun k => ?_) (x:=k0) ?_
    · show 0 ≤ -(f k*L k)
      by_cases hk' : dist k k0<r
      · have := hball (Metric.mem_ball.mpr hk')
        simp only [mem_setOf_eq] at this
        nlinarith [hf0 k]
      · have : f k=0 := max_eq_left (by linarith [not_lt.mp hk'])
        simp [this]
    · have : f k0=r := by simp [f,hr.le]
      simp only [this]; exact neg_ne_zero.mpr (mul_ne_zero hr.ne' hk.ne)
  rw [integral_neg,hint] at hneg
  linarith

/-- **Product weights are represented by `Re L_W`.** -/
theorem rep_prod {g1 g2 : SlabWave → ℝ} (c1 : Continuous g1) (c2 : Continuous g2) :
    IsRep p (fun x => g1 x.1*g2 x.2) (fun k => (LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k).re) := by
  obtain ⟨G1,b1⟩ := isCompact_univ.exists_bound_of_continuousOn (Complex.continuous_ofReal.comp c1).continuousOn
  obtain ⟨G2,b2⟩ := isCompact_univ.exists_bound_of_continuousOn (Complex.continuous_ofReal.comp c2).continuousOn
  have p1 : 0 ≤ G1 := (norm_nonneg _).trans (b1 0 trivial)
  have p2 : 0 ≤ G2 := (norm_nonneg _).trans (b2 0 trivial)
  have cc1 := Complex.continuous_ofReal.comp c1; have cc2 := Complex.continuous_ofReal.comp c2
  have bb1 : ∀ k,‖(g1 k:ℂ)‖ ≤ G1 := fun k => b1 k trivial
  have bb2 : ∀ k,‖(g2 k:ℂ)‖ ≤ G2 := fun k => b2 k trivial
  refine ⟨Complex.continuous_re.comp (LW_cont p cc1 cc2 p1 p2 bb1 bb2),fun f cf => ?_⟩
  have t := LW_test p cc1 cc2 p1 p2 bb1 bb2 (Complex.continuous_ofReal.comp cf)
  have i : Integrable (fun k => (f k:ℂ)*LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k) waveLaw :=
    ((Complex.continuous_ofReal.comp cf).mul (LW_cont p cc1 cc2 p1 p2 bb1 bb2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e1 : (fun k => f k*(LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k).re)=
      fun k => ((f k:ℂ)*LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k).re := funext fun k => by
    rw [Complex.re_ofReal_mul]
  simp only [Function.comp_def] at t
  rw [e1,show (∫ k,((f k:ℂ)*LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k).re ∂waveLaw)=
    (∫ k,(f k:ℂ)*LW ν (fun k => (g1 k:ℂ)) (fun k => (g2 k:ℂ)) k ∂waveLaw).re from integral_re i,t]
  congr 2
  have e2 : (fun k : FreeWaves => (f k.1:ℂ)*(g1 k.2.1:ℂ)*(g2 k.2.2:ℂ))=
      fun k => (f k.1:ℂ)*((fun x : Inner2 => ((g1 x.1*g2 x.2:ℝ):ℂ)) (k.2.1,k.2.2)) :=
    funext fun k => by push_cast; ring
  simp only [RF,e2]

theorem rep_congr (h : IsRep p G L) (eG : ∀ x,G x=G' x) (eL : ∀ k,L k=L' k) : IsRep p G' L' := by
  have e1 : G=G' := funext eG; have e2 : L=L' := funext eL
  subst e1 e2; exact h

theorem wW_one (F : FreeWaves → ℂ) (k : FreeWaves) : wW ν F k=F k*wW ν (fun _ => 1) k := by
  simp only [wW]; ring

include p in
theorem RF_bound {f : SlabWave → ℂ} {H : Inner2 → ℂ} {Fb Hb W : ℝ} (hf : ∀ k,‖f k‖ ≤ Fb)
    (hH : ∀ x,‖H x‖ ≤ Hb) (hW : ∀ k,‖wW ν (fun _ => (1:ℂ)) k‖ ≤ W) (pF : 0 ≤ Fb) (pH : 0 ≤ Hb) :
    ‖RF p f H‖ ≤ 3*(Fb*Hb*W*(ρ).real univ) := by
  have one : ∀ T : FreeWaves → FreeWaves,
      ‖∫ k,wW ν (fun k => f k.1*H (k.2.1,k.2.2)) (T k) ∂ρ‖ ≤ Fb*Hb*W*(ρ).real univ := by
    intro T
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun k => ?_)
    rw [wW_one,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hf _) (hH _) (norm_nonneg _) pF) (hW _) (norm_nonneg _) (by positivity)
  simp only [RF]
  have := one invertThird; have := one (fun k => swapIn (invertThird k))
  have := one (fun k => lastIn (swapIn (invertThird k)))
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  linarith

include p in
theorem RF_lim {f : SlabWave → ℂ} (cf : Continuous f) {Gs : ℕ → Inner2 → ℂ} {G : Inner2 → ℂ}
    (cGs : ∀ n,Continuous (Gs n)) (cG : Continuous G)
    (hu : ∀ ε>0,∃ N,∀ n ≥ N,∀ x,‖Gs n x-G x‖ ≤ ε) :
    Tendsto (fun n => RF p f (Gs n)) atTop (𝓝 (RF p f G)) := by
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn (wW_cont (ν:=ν) p
    (F:=fun _ => (1:ℂ)) continuous_const).continuousOn
  obtain ⟨Fb,hFb⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have pF : 0 ≤ Fb := (norm_nonneg _).trans (hFb 0 trivial)
  have pW : 0 ≤ W := (norm_nonneg _).trans (hW 0 trivial)
  set c := 3*(Fb*W*(ρ).real univ)+1
  have hc : 0<c := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := hu (ε/(2*c)) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have e : RF p f (Gs n)=RF p f G+RF p f (fun x => Gs n x-G x) := by
    rw [← RF_add p cf cG ((cGs n).sub cG)]; congr 1; funext x; ring
  rw [dist_eq_norm,e,add_sub_cancel_left]
  have hb := RF_bound p (fun k => hFb k trivial) (hN n hn) (fun k => hW k trivial) pF (by positivity)
  calc _ ≤ 3*(Fb*(ε/(2*c))*W*(ρ).real univ) := hb
    _=ε/(2*c)*(c-1) := by simp only [c]; ring
    _<ε := by
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; nlinarith

/-- `|L_H|\le M L_1` for `|H|\le M`. -/
theorem rep_bound {H : Inner2 → ℝ} {Lh L1 : SlabWave → ℝ} (cH : Continuous H) (h : IsRep p H Lh)
    (h1 : IsRep p (fun x => (1:ℝ)*1) L1) {M : ℝ} (hM : ∀ x,|H x| ≤ M) (k : SlabWave) :
    |Lh k| ≤ M*L1 k := by
  have a := rep_add p (continuous_const.mul continuous_const) ((continuous_const).mul cH)
    (rep_smul p M h1) (rep_smul p (-1) h)
  have b := rep_add p (continuous_const.mul continuous_const) ((continuous_const).mul cH)
    (rep_smul p M h1) (rep_smul p 1 h)
  have na := rep_nonneg p a (fun x => by show 0 ≤ M*(1*1)+-1*H x; have := hM x; nlinarith [neg_abs_le (H x),le_abs_self (H x)]) k
  have nb := rep_nonneg p b (fun x => by show 0 ≤ M*(1*1)+1*H x; have := hM x; nlinarith [neg_abs_le (H x),le_abs_self (H x)]) k
  simp only at na nb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- **Closure**: uniform limits of represented weights are represented. -/
theorem rep_closed {G : Inner2 → ℝ} (cG : Continuous G) {Gs : ℕ → Inner2 → ℝ} (cGs : ∀ n,Continuous (Gs n))
    {Ls : ℕ → SlabWave → ℝ} (hrep : ∀ n,IsRep p (Gs n) (Ls n))
    (hu : ∀ ε>0,∃ N,∀ n ≥ N,∀ x,|Gs n x-G x| ≤ ε) : ∃ L,IsRep p G L := by
  have h1 := rep_prod p (g1:=fun _ => (1:ℝ)) (g2:=fun _ => (1:ℝ)) continuous_const continuous_const
  set L1 := fun k => (LW ν (fun k => ((fun _ => (1:ℝ)) k:ℂ)) (fun k => ((fun _ => (1:ℝ)) k:ℂ)) k).re
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h1.1.continuousOn
  have pB : 0 ≤ B := (norm_nonneg _).trans (hB 0 trivial)
  have L1b : ∀ k,L1 k ≤ B := fun k => (le_abs_self _).trans (hB k trivial)
  have L10 : ∀ k,0 ≤ L1 k := rep_nonneg p h1 (fun _ => by norm_num)
  -- the representatives as continuous maps
  let Lc : ℕ → C(SlabWave,ℝ) := fun n => ⟨Ls n,(hrep n).1⟩
  have hd : ∀ n m,∀ M,(∀ x,|Gs n x-Gs m x| ≤ M) → dist (Lc n) (Lc m) ≤ M*B := by
    intro n m M hM
    have r := rep_add p (cGs n) (continuous_const.mul (cGs m)) (hrep n) (rep_smul p (-1) (hrep m))
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine (ContinuousMap.dist_le (by positivity)).mpr fun k => ?_
    have := rep_bound p ((cGs n).add (continuous_const.mul (cGs m))) r h1
      (M:=M) (fun x => by simpa [sub_eq_add_neg] using hM x) k
    rw [Real.dist_eq]
    simp only [ContinuousMap.coe_mk,Lc]
    calc |Ls n k-Ls m k|=|Ls n k+-1*Ls m k| := by ring_nf
      _ ≤ M*L1 k := this
      _ ≤ M*B := mul_le_mul_of_nonneg_left (L1b k) M0
  have cs : CauchySeq Lc := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := hu (ε/(4*(B+1))) (by positivity)
    refine ⟨N,fun n hn => (hd n N (ε/(4*(B+1))+ε/(4*(B+1))) fun x => ?_).trans_lt ?_⟩
    · calc |Gs n x-Gs N x| ≤ |Gs n x-G x|+|Gs N x-G x| := by
            rw [show Gs n x-Gs N x=(Gs n x-G x)-(Gs N x-G x) by ring]; exact abs_sub _ _
        _ ≤ ε/(4*(B+1))+ε/(4*(B+1)) := add_le_add (hN n hn x) (hN N le_rfl x)
    · rw [show (ε/(4*(B+1))+ε/(4*(B+1)))*B=ε/2*(B/(B+1)) by field_simp; ring]
      have : B/(B+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
  obtain ⟨Lim,hLim⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨Lim,Lim.continuous,fun f cf => ?_⟩
  obtain ⟨Fb,hFb⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have pF : 0 ≤ Fb := (norm_nonneg _).trans (hFb 0 trivial)
  have t1 : Tendsto (fun n => ∫ k,f k*Ls n k ∂waveLaw) atTop (𝓝 (∫ k,f k*Lim k ∂waveLaw)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hLim (ε/(2*(Fb+1))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have i1 : Integrable (fun k => f k*Ls n k) waveLaw :=
      (cf.mul (hrep n).1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun k => f k*Lim k) waveLaw :=
      (cf.mul Lim.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm,← integral_sub i1 i2]
    have hb : ∀ k,‖f k*Ls n k-f k*Lim k‖ ≤ Fb*(ε/(2*(Fb+1))) := fun k => by
      rw [← mul_sub,norm_mul]
      refine mul_le_mul (hFb k trivial) ?_ (norm_nonneg _) pF
      have := ContinuousMap.dist_apply_le_dist (f:=Lc n) (g:=Lim) k
      rw [Real.dist_eq] at this
      exact this.trans (hN n hn).le
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans_lt ?_
    rw [probReal_univ,mul_one]
    rw [show Fb*(ε/(2*(Fb+1)))=ε/2*(Fb/(Fb+1)) by field_simp]
    have : Fb/(Fb+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have t2 : Tendsto (fun n => ((3*(π:ℂ)/8)*RF p (fun k => (f k:ℂ)) (fun x => (Gs n x:ℂ))).re) atTop
      (𝓝 (((3*(π:ℂ)/8)*RF p (fun k => (f k:ℂ)) (fun x => (G x:ℂ))).re)) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp ((RF_lim p (Complex.continuous_ofReal.comp cf)
      (fun n => Complex.continuous_ofReal.comp (cGs n)) (Complex.continuous_ofReal.comp cG)
      (fun ε hε => ?_)).const_mul _)
    obtain ⟨N,hN⟩ := hu ε hε
    exact ⟨N,fun n hn x => by
      simp only [Function.comp_apply]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hN n hn x⟩
  exact tendsto_nhds_unique t1 (t2.congr fun n => ((hrep n).2 f cf).symm)

/-- The product weights `g_1(k_1)g_2(k_2)`. -/
def prodW : Set C(Inner2,ℝ) := {G | ∃ g1 g2 : C(SlabWave,ℝ),∀ x,G x=g1 x.1*g2 x.2}

theorem prodW_mul {a b : C(Inner2,ℝ)} (ha : a ∈ prodW) (hb : b ∈ prodW) : a*b ∈ prodW := by
  obtain ⟨g1,g2,e⟩ := ha; obtain ⟨h1,h2,f⟩ := hb
  exact ⟨g1*h1,g2*h2,fun x => by simp only [ContinuousMap.mul_apply,e,f]; ring⟩

theorem span_mul {a b : C(Inner2,ℝ)} (ha : a ∈ Submodule.span ℝ prodW) (hb : b ∈ Submodule.span ℝ prodW) :
    a*b ∈ Submodule.span ℝ prodW := by
  have hP : ∀ a ∈ prodW,∀ b ∈ Submodule.span ℝ prodW,a*b ∈ Submodule.span ℝ prodW := by
    intro a ha b hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (prodW_mul ha hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  induction ha using Submodule.span_induction with
  | mem x hx => exact hP x hx b hb
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The algebra spanned by the product weights. -/
def prodAlg : Subalgebra ℝ C(Inner2,ℝ) :=
  (Submodule.span ℝ prodW).toSubalgebra (Submodule.subset_span ⟨1,1,fun x => by simp⟩)
    fun _ _ hx hy => span_mul hx hy

theorem prodAlg_sep : prodAlg.SeparatesPoints := by
  intro x y hxy
  by_cases h1 : x.1=y.1
  · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
    let g : C(SlabWave,ℝ) := ⟨fun k => dist k x.2,continuous_id.dist continuous_const⟩
    let G : C(Inner2,ℝ) := ⟨fun z => 1*g z.2,continuous_const.mul (g.continuous.comp continuous_snd)⟩
    refine ⟨G,⟨G,Submodule.subset_span ⟨1,g,fun z => by simp [G]⟩,rfl⟩,?_⟩
    simp [G,g,dist_comm]; exact h2
  · let g : C(SlabWave,ℝ) := ⟨fun k => dist k x.1,continuous_id.dist continuous_const⟩
    let G : C(Inner2,ℝ) := ⟨fun z => g z.1*1,(g.continuous.comp continuous_fst).mul continuous_const⟩
    refine ⟨G,⟨G,Submodule.subset_span ⟨g,1,fun z => by simp [G]⟩,rfl⟩,?_⟩
    simp [G,g,dist_comm]; exact h1

theorem rep_span {G : C(Inner2,ℝ)} (hG : G ∈ Submodule.span ℝ prodW) : ∃ L,IsRep p G L := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g1,g2,e⟩ := hx
    exact ⟨_,rep_congr p (rep_prod p g1.continuous g2.continuous) (fun z => (e z).symm) (fun _ => rfl)⟩
  | zero =>
    obtain ⟨L,h⟩ : ∃ L,IsRep p (fun x => (1:ℝ)*1) L := ⟨_,rep_prod p (g1:=fun _ => (1:ℝ))
      (g2:=fun _ => (1:ℝ)) continuous_const continuous_const⟩
    exact ⟨_,rep_congr p (rep_smul p 0 h) (fun _ => by simp) (fun _ => rfl)⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,h⟩ := hx; obtain ⟨L',h'⟩ := hy
    exact ⟨_,rep_congr p (rep_add p x.continuous y.continuous h h') (fun _ => rfl) (fun _ => rfl)⟩
  | smul r x _ hx =>
    obtain ⟨L,h⟩ := hx
    exact ⟨_,rep_congr p (rep_smul p r h) (fun _ => rfl) (fun _ => rfl)⟩

/-- **Every continuous weight is represented** (Stone–Weierstrass and closure). -/
theorem rep_all (G : C(Inner2,ℝ)) : ∃ L,IsRep p G L := by
  have hs : ∀ n : ℕ,∃ g : prodAlg,∀ x,‖(g : C(Inner2,ℝ)) x-G x‖<1/((n:ℝ)+1) := fun n =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints prodAlg prodAlg_sep G
      G.continuous _ (by positivity)
  choose g hg using hs
  have hr : ∀ n,∃ L,IsRep p ((g n : C(Inner2,ℝ)) : Inner2 → ℝ) L := fun n => rep_span p (g n).2
  choose Ls hLs using hr
  refine rep_closed p G.continuous (fun n => (g n : C(Inner2,ℝ)).continuous) hLs fun ε hε => ?_
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N,fun n hn x => ?_⟩
  have := hg n x
  rw [Real.norm_eq_abs] at this
  have hnN : (N:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have h1 : 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) hnN
  linarith

/-- The representation of a continuous weight. -/
def Lrep (G : C(Inner2,ℝ)) : SlabWave → ℝ := Classical.choose (rep_all p G)

theorem Lrep_spec (G : C(Inner2,ℝ)) : IsRep p G (Lrep p G) := Classical.choose_spec (rep_all p G)

/-- The positive functional `G ↦ L_G(k)` on the fibre. -/
def fibreFunctional (k : SlabWave) : C_c(Inner2,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => Lrep p f.toContinuousMap k
      map_add' := fun f g => by
        have := rep_unique p (Lrep_spec p (f+g).toContinuousMap)
          (rep_add p f.continuous g.continuous (Lrep_spec p f.toContinuousMap) (Lrep_spec p g.toContinuousMap))
        exact congrFun this k
      map_smul' := fun c f => by
        have := rep_unique p (Lrep_spec p (c•f).toContinuousMap) (rep_smul p c (Lrep_spec p f.toContinuousMap))
        exact congrFun this k }
    fun f hf => rep_nonneg p (Lrep_spec p f.toContinuousMap) (fun x => hf x) k

/-- **The fibre measure** `μ_k`: `∫G\,dμ_k=L_G(k)` for every continuous weight. -/
def fibreMeasure (k : SlabWave) : Measure Inner2 := RealRMK.rieszMeasure (fibreFunctional p k)

theorem fibre_integral (k : SlabWave) (G : C(Inner2,ℝ)) :
    ∫ x,G x ∂(fibreMeasure p k)=Lrep p G k := by
  have := RealRMK.integral_rieszMeasure (fibreFunctional p k) (CompactlySupportedContinuousMap.continuousMapEquiv G)
  exact this

end
end SlabHeat3D.EulerSum
