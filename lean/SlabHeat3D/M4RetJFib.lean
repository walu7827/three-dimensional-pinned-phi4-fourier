import SlabHeat3D.M4DirSlabStrict

/-!
# M4: eq:dir-J, the fibre measures against weights that depend on the outer wave

directional.tex, eq:dir-J and le:dir-return ("removing the width as in le:lambda gives eq:dir-J").
The fibre measure `ν^P_k` of one resonant pattern was built from weights `G(x)` of the two inner
waves alone. The legs of the return kernel read the dependent wave `k_3=-(k_0+k_1+k_2)` and so depend
on the outer wave `k_0`. For every continuous `H` on `(k_0,x)` the function
`k_0↦∫H(k_0,x)\,dν^P_{k_0}(x)` is continuous and represents `H` on the pattern (`repH_all`):
products `h(k_0)G(x)` are represented by `h·L_G`, the representation is linear and passes to
uniform limits by the mass bound, and the products span a dense algebra.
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

/-- The resonant side of one pattern for a weight `H` of all three free waves. -/
def RH (b1 b2 : Bool) (f : SlabWave → ℂ) (H : FreeWaves → ℂ) : ℂ :=
  ∫ k,wW ν (fun k => f k.1*H k) (patT b1 b2 k) ∂ρ

/-- The fibre integral `k_0↦∫H(k_0,x)\,dν^P_{k_0}(x)`. -/
def fibInt (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)) (H : FreeWaves → ℝ) (k0 : SlabWave) : ℝ :=
  ∫ x,H (k0,x) ∂(fibreMeasure p b1 b2 hb k0)

/-- The fibre integral represents `H` on the pattern. -/
def RepH (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)) (H : FreeWaves → ℝ) : Prop :=
  Continuous (fibInt p b1 b2 hb H) ∧ ∀ f : SlabWave → ℝ,Continuous f →
    ∫ k,f k*fibInt p b1 b2 hb H k ∂waveLaw=((3*(π:ℂ)/8)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ))).re

variable {b1 b2 : Bool} (hb : ¬(b1=true ∧ b2=true))

theorem fib_integrable {H : FreeWaves → ℝ} (cH : Continuous H) (k0 : SlabWave) :
    Integrable (fun x => H (k0,x)) (fibreMeasure p b1 b2 hb k0) :=
  (cH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem RH_integrable {f : SlabWave → ℂ} {H : FreeWaves → ℂ} (cf : Continuous f) (cH : Continuous H) :
    Integrable (fun k => wW ν (fun k => f k.1*H k) (patT b1 b2 k)) ρ :=
  integrableρ p ((wW_cont p ((cf.comp continuous_fst).mul cH)).comp (patT_cont b1 b2))

theorem repH_congr {H H' : FreeWaves → ℝ} (h : RepH p b1 b2 hb H) (e : ∀ k,H k=H' k) : RepH p b1 b2 hb H' := by
  have e' : H=H' := funext e
  subst e'; exact h

theorem repH_prod {h : SlabWave → ℝ} (ch : Continuous h) (G : C(Inner2,ℝ)) :
    RepH p b1 b2 hb (fun k => h k.1*G k.2) := by
  have r := Lrep_spec p b1 b2 hb G
  have e : fibInt p b1 b2 hb (fun k => h k.1*G k.2)=fun k0 => h k0*Lrep p b1 b2 hb G k0 := by
    funext k0
    simp only [fibInt]
    rw [integral_const_mul,fibre_integral]
  rw [RepH,e]
  refine ⟨ch.mul r.1,fun f cf => ?_⟩
  have t := r.2 (fun k => f k*h k) (cf.mul ch)
  have e1 : (fun k => f k*(h k*Lrep p b1 b2 hb G k))=fun k => (f k*h k)*Lrep p b1 b2 hb G k :=
    funext fun k => by ring
  rw [e1,t]
  congr 3
  simp only [RF,RH]
  congr 1; funext k; congr 1; funext q
  push_cast; ring

theorem repH_add {H H' : FreeWaves → ℝ} (cH : Continuous H) (cH' : Continuous H') (h : RepH p b1 b2 hb H)
    (h' : RepH p b1 b2 hb H') : RepH p b1 b2 hb (fun k => H k+H' k) := by
  have e : fibInt p b1 b2 hb (fun k => H k+H' k)=fun k0 => fibInt p b1 b2 hb H k0+fibInt p b1 b2 hb H' k0 := by
    funext k0
    simp only [fibInt]
    rw [integral_add (fib_integrable p hb cH k0) (fib_integrable p hb cH' k0)]
  rw [RepH,e]
  refine ⟨h.1.add h'.1,fun f cf => ?_⟩
  have i1 : Integrable (fun k => f k*fibInt p b1 b2 hb H k) waveLaw :=
    (cf.mul h.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun k => f k*fibInt p b1 b2 hb H' k) waveLaw :=
    (cf.mul h'.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : (fun k => f k*(fibInt p b1 b2 hb H k+fibInt p b1 b2 hb H' k))=
      fun k => f k*fibInt p b1 b2 hb H k+f k*fibInt p b1 b2 hb H' k := funext fun k => by ring
  have cf' := Complex.continuous_ofReal.comp cf
  have a : Integrable (fun k => wW ν (fun k => (f k.1:ℂ)*(H k:ℂ)) (patT b1 b2 k)) ρ :=
    RH_integrable p cf' (Complex.continuous_ofReal.comp cH)
  have b : Integrable (fun k => wW ν (fun k => (f k.1:ℂ)*(H' k:ℂ)) (patT b1 b2 k)) ρ :=
    RH_integrable p cf' (Complex.continuous_ofReal.comp cH')
  have eR : RH p b1 b2 (fun k => (f k:ℂ)) (fun k => ((H k+H' k:ℝ):ℂ))=
      RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ))+RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H' k:ℂ)) := by
    simp only [RH]
    rw [← integral_add a b]
    congr 1; funext k
    rw [← wW_add]; congr 1; funext q; push_cast; ring
  rw [e1,integral_add i1 i2,h.2 f cf,h'.2 f cf,eR,mul_add,Complex.add_re]

theorem repH_smul (c : ℝ) {H : FreeWaves → ℝ} (h : RepH p b1 b2 hb H) : RepH p b1 b2 hb (fun k => c*H k) := by
  have e : fibInt p b1 b2 hb (fun k => c*H k)=fun k0 => c*fibInt p b1 b2 hb H k0 := by
    funext k0; simp only [fibInt]; rw [integral_const_mul]
  rw [RepH,e]
  refine ⟨continuous_const.mul h.1,fun f cf => ?_⟩
  have eR : RH p b1 b2 (fun k => (f k:ℂ)) (fun k => ((c*H k:ℝ):ℂ))=(c:ℂ)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ)) := by
    simp only [RH]
    rw [← integral_const_mul]
    congr 1; funext k
    rw [← wW_smul]; congr 1; funext q; push_cast; ring
  have e1 : (fun k => f k*(c*fibInt p b1 b2 hb H k))=fun k => c*(f k*fibInt p b1 b2 hb H k) := funext fun k => by ring
  rw [e1,integral_const_mul,h.2 f cf,eR,mul_left_comm,Complex.re_ofReal_mul]

/-- The mass of the fibre measure is bounded. -/
theorem fib_mass_bound : ∃ B : ℝ,0 ≤ B ∧ ∀ k0,(fibreMeasure p b1 b2 hb k0).real univ ≤ B := by
  have c := (Lrep_spec p b1 b2 hb ⟨fun _ => 1,continuous_const⟩).1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨B,(norm_nonneg _).trans (hB 0 trivial),fun k0 => ?_⟩
  rw [fibre_mass]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB k0 trivial)

theorem RH_bound {f : SlabWave → ℂ} {H : FreeWaves → ℂ} {Fb Hb W : ℝ} (hf : ∀ k,‖f k‖ ≤ Fb)
    (hH : ∀ k,‖H k‖ ≤ Hb) (hW : ∀ k,‖wW ν (fun _ => (1:ℂ)) k‖ ≤ W) (pF : 0 ≤ Fb) (pH : 0 ≤ Hb) :
    ‖RH p b1 b2 f H‖ ≤ Fb*Hb*W*(ρ).real univ := by
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun k => ?_)
  rw [wW_one,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (hf _) (hH _) (norm_nonneg _) pF) (hW _) (norm_nonneg _) (by positivity)

theorem eq_of_close {X Y K : ℝ} (h : ∀ ε>0,|X-Y| ≤ K*ε) : X=Y := by
  by_contra hne
  have hpos : 0 < |X-Y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hK : 0 ≤ K := by
    have h1 := h 1 one_pos
    linarith [abs_nonneg (X-Y)]
  have := h (|X-Y|/(2*(K+1))) (by positivity)
  rw [show K*(|X-Y|/(2*(K+1)))=|X-Y| * (K/(2*(K+1))) by field_simp] at this
  have : K/(2*(K+1))<1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- **Closure**: uniform limits of represented weights are represented. -/
theorem repH_closed {H : FreeWaves → ℝ} (cH : Continuous H) {Hs : ℕ → FreeWaves → ℝ} (cHs : ∀ n,Continuous (Hs n))
    (hrep : ∀ n,RepH p b1 b2 hb (Hs n)) (hu : ∀ ε>0,∃ N,∀ n ≥ N,∀ k,|Hs n k-H k| ≤ ε) : RepH p b1 b2 hb H := by
  obtain ⟨B,hB0,hB⟩ := fib_mass_bound p hb
  have close : ∀ ε>0,∃ N,∀ n ≥ N,∀ k0,|fibInt p b1 b2 hb (Hs n) k0-fibInt p b1 b2 hb H k0| ≤ ε*B := by
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    refine ⟨N,fun n hn k0 => ?_⟩
    simp only [fibInt]
    rw [← integral_sub (fib_integrable p hb (cHs n) k0) (fib_integrable p hb cH k0),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)).trans
      (mul_le_mul_of_nonneg_left (hB k0) hε.le)
    rw [Real.norm_eq_abs]; exact hN n hn _
  have cont : Continuous (fibInt p b1 b2 hb H) := by
    refine TendstoUniformly.continuous (F:=fun n => fibInt p b1 b2 hb (Hs n)) (p:=atTop) ?_
      (Eventually.of_forall fun n => (hrep n).1).frequently
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := close (ε/(2*(B+1))) (by positivity)
    refine eventually_atTop.mpr ⟨N,fun n hn k0 => ?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    calc _ ≤ ε/(2*(B+1))*B := hN n hn k0
      _ < ε := by
        rw [show ε/(2*(B+1))*B=ε*(B/(2*(B+1))) by field_simp]
        have : B/(2*(B+1))<1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
  refine ⟨cont,fun f cf => ?_⟩
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn (wW_cont (ν:=ν) p
    (F:=fun _ => (1:ℂ)) continuous_const).continuousOn
  obtain ⟨Fb,hFb⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have pF : 0 ≤ Fb := (norm_nonneg _).trans (hFb 0 trivial)
  have pW : 0 ≤ W := (norm_nonneg _).trans (hW 0 trivial)
  have cf' := Complex.continuous_ofReal.comp cf
  refine eq_of_close (K:=Fb*B+‖(3*(π:ℂ)/8)‖*(Fb*W*(ρ).real univ)) fun ε hε => ?_
  obtain ⟨N,hN⟩ := close ε hε
  obtain ⟨N',hN'⟩ := hu ε hε
  set n := max N N'
  have i1 : Integrable (fun k => f k*fibInt p b1 b2 hb (Hs n) k) waveLaw :=
    (cf.mul (hrep n).1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun k => f k*fibInt p b1 b2 hb H k) waveLaw :=
    (cf.mul cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have d1 : |(∫ k,f k*fibInt p b1 b2 hb H k ∂waveLaw)-∫ k,f k*fibInt p b1 b2 hb (Hs n) k ∂waveLaw| ≤ Fb*(ε*B) := by
    rw [← integral_sub i2 i1,← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ:=waveLaw) (C:=Fb*(ε*B))
      (f:=fun k => f k*fibInt p b1 b2 hb H k-f k*fibInt p b1 b2 hb (Hs n) k) (ae_of_all _ fun k => by
        dsimp only
        rw [← mul_sub,norm_mul,Real.norm_eq_abs (_-_),abs_sub_comm]
        exact mul_le_mul (hFb k trivial) (hN n (le_max_left _ _) k) (abs_nonneg _) pF)
    rwa [probReal_univ,mul_one] at this
  have aS : Integrable (fun k => wW ν (fun k => (f k.1:ℂ)*(Hs n k:ℂ)) (patT b1 b2 k)) ρ :=
    RH_integrable p cf' (Complex.continuous_ofReal.comp (cHs n))
  have aH : Integrable (fun k => wW ν (fun k => (f k.1:ℂ)*(H k:ℂ)) (patT b1 b2 k)) ρ :=
    RH_integrable p cf' (Complex.continuous_ofReal.comp cH)
  have eD : RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (Hs n k:ℂ))-RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ))=
      RH p b1 b2 (fun k => (f k:ℂ)) (fun k => ((Hs n k-H k:ℝ):ℂ)) := by
    simp only [RH]
    rw [← integral_sub aS aH]
    congr 1; funext k
    simp only [wW]; push_cast; ring
  have hD : ‖RH p b1 b2 (fun k => (f k:ℂ)) (fun k => ((Hs n k-H k:ℝ):ℂ))‖ ≤ Fb*ε*W*(ρ).real univ :=
    RH_bound p (fun k => by rw [Complex.norm_real]; exact hFb k trivial) (fun k => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hN' n (le_max_right _ _) k) (fun k => hW k trivial) pF hε.le
  have d2 : |((3*(π:ℂ)/8)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (Hs n k:ℂ))).re-
      ((3*(π:ℂ)/8)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ))).re| ≤
      ‖(3*(π:ℂ)/8)‖*(Fb*ε*W*(ρ).real univ) := by
    rw [← Complex.sub_re,← mul_sub,eD]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  rw [(hrep n).2 f cf] at d1
  have : |(∫ k,f k*fibInt p b1 b2 hb H k ∂waveLaw)-((3*(π:ℂ)/8)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (H k:ℂ))).re| ≤
      Fb*(ε*B)+‖(3*(π:ℂ)/8)‖*(Fb*ε*W*(ρ).real univ) := by
    calc _ ≤ _ := abs_sub_le _ (((3*(π:ℂ)/8)*RH p b1 b2 (fun k => (f k:ℂ)) (fun k => (Hs n k:ℂ))).re) _
      _ ≤ _ := add_le_add d1 d2
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The product weights `h(k_0)G(x)`. -/
def prodH : Set C(FreeWaves,ℝ) := {H | ∃ (h : C(SlabWave,ℝ)) (G : C(Inner2,ℝ)),∀ k,H k=h k.1*G k.2}

theorem prodH_mul {a b : C(FreeWaves,ℝ)} (ha : a ∈ prodH) (hb : b ∈ prodH) : a*b ∈ prodH := by
  obtain ⟨g1,g2,e⟩ := ha; obtain ⟨h1,h2,f⟩ := hb
  exact ⟨g1*h1,g2*h2,fun x => by simp only [ContinuousMap.mul_apply,e,f]; ring⟩

theorem spanH_mul {a b : C(FreeWaves,ℝ)} (ha : a ∈ Submodule.span ℝ prodH) (hb : b ∈ Submodule.span ℝ prodH) :
    a*b ∈ Submodule.span ℝ prodH := by
  have hP : ∀ a ∈ prodH,∀ b ∈ Submodule.span ℝ prodH,a*b ∈ Submodule.span ℝ prodH := by
    intro a ha b hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (prodH_mul ha hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  induction ha using Submodule.span_induction with
  | mem x hx => exact hP x hx b hb
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

def prodAlgH : Subalgebra ℝ C(FreeWaves,ℝ) :=
  (Submodule.span ℝ prodH).toSubalgebra (Submodule.subset_span ⟨1,1,fun x => by simp⟩)
    fun _ _ hx hy => spanH_mul hx hy

theorem prodAlgH_sep : prodAlgH.SeparatesPoints := by
  intro x y hxy
  by_cases h1 : x.1=y.1
  · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
    let g : C(Inner2,ℝ) := ⟨fun k => dist k x.2,continuous_id.dist continuous_const⟩
    let G : C(FreeWaves,ℝ) := ⟨fun z => 1*g z.2,continuous_const.mul (g.continuous.comp continuous_snd)⟩
    refine ⟨G,⟨G,Submodule.subset_span ⟨1,g,fun z => by simp [G]⟩,rfl⟩,?_⟩
    simp [G,g,dist_comm]; exact h2
  · let g : C(SlabWave,ℝ) := ⟨fun k => dist k x.1,continuous_id.dist continuous_const⟩
    let G : C(FreeWaves,ℝ) := ⟨fun z => g z.1*1,(g.continuous.comp continuous_fst).mul continuous_const⟩
    refine ⟨G,⟨G,Submodule.subset_span ⟨g,1,fun z => by simp [G]⟩,rfl⟩,?_⟩
    simp [G,g,dist_comm]; exact h1

theorem repH_span {H : C(FreeWaves,ℝ)} (hH : H ∈ Submodule.span ℝ prodH) : RepH p b1 b2 hb H := by
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,G,e⟩ := hx
    exact repH_congr p hb (repH_prod p hb h.continuous G) (fun k => (e k).symm)
  | zero =>
    exact repH_congr p hb (repH_smul p hb 0 (repH_prod p hb (h:=fun _ => 1) continuous_const 1))
      (fun k => by simp)
  | add x y _ _ hx hy =>
    exact repH_congr p hb (repH_add p hb x.continuous y.continuous hx hy) (fun _ => rfl)
  | smul r x _ hx =>
    exact repH_congr p hb (repH_smul p hb r hx) (fun _ => rfl)

/-- **Every continuous weight of the three free waves is represented by its fibre integral.** -/
theorem repH_all (H : C(FreeWaves,ℝ)) : RepH p b1 b2 hb H := by
  have hs : ∀ n : ℕ,∃ g : prodAlgH,∀ x,‖(g : C(FreeWaves,ℝ)) x-H x‖<1/((n:ℝ)+1) := fun n =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints prodAlgH prodAlgH_sep H
      H.continuous _ (by positivity)
  choose g hg using hs
  refine repH_closed p hb H.continuous (fun n => (g n : C(FreeWaves,ℝ)).continuous)
    (fun n => repH_span p hb (g n).2) fun ε hε => ?_
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N,fun n hn x => ?_⟩
  have := hg n x
  rw [Real.norm_eq_abs] at this
  have hnN : (N:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have h1 : 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) hnN
  linarith

end
end SlabHeat3D.EulerSum
