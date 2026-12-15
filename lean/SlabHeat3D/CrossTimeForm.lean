import SlabHeat3D.FourLegBound
import SlabHeat3D.CrossTimeDecay
import SlabHeat3D.CollisionSplit

/-! # M3, Proposition pr:gap: the cross form at fixed time

Paper (proof of Proposition pr:gap): "Regularize the delta by the Poisson
kernel … the time representation … For each cross term at fixed time …
its operator norm is bounded by … `C(1+|t|)^{-7/3}`."

At time `u` the cross form carries `cos(uΦ)`. Each cross pair `i≠j` splits
into the two exponentials `e^{±iuΦ}`, which factor over the legs; the two
untested legs carry `e^{±iuΩ}/Ω²`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate

variable {ν : ℝ}

/-- The phase sign of leg `l` in `e^{±iuΦ}`. -/
def sg (σ : Bool) (l : Fin 4) : Bool := if σ then collisionSigns l else !collisionSigns l

/-- The four leg factors of the pair `(i,j)` in `e^{±iuΦ}w_iw_j h_i f_j`. -/
def pairLegs (ν u : ℝ) (σ : Bool) (i j : Fin 4) (h f : SlabWave → ℂ) (l : Fin 4) (y : SlabWave) : ℂ :=
  legPhase ν u (sg σ l) y*(if l=i then h y/(bareFrequency ν (0,y):ℂ) else
    if l=j then f y/(bareFrequency ν (0,y):ℂ) else ((bareFrequency ν (0,y):ℂ)^2)⁻¹)

theorem phase_prod (u : ℝ) (σ : Bool) (k : FreeWaves) :
    ∏ l,legPhase ν u (sg σ l) (collisionWaves k l)=
      Complex.exp ((((if σ then 1 else -1)*u*collisionPhase ν k:ℝ):ℂ)*Complex.I) := by
  unfold legPhase collisionPhase
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_mul]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases σ <;> cases hl : collisionSigns l <;> simp [sg,waveSign,hl] <;> ring

theorem cos_exp (x : ℝ) : (Real.cos x:ℂ)=(Complex.exp (((1*x:ℝ):ℂ)*Complex.I)+
    Complex.exp ((((-1)*x:ℝ):ℂ)*Complex.I))/2 := by
  rw [Complex.ofReal_cos,Complex.cos]
  push_cast; ring_nf

set_option maxHeartbeats 4000000 in
/-- **The pair term splits into two factorized four-leg products.** -/
theorem pair_point (p : 0<ν) (u : ℝ) {i j : Fin 4} (hij : i ≠ j) (h f : SlabWave → ℂ) (k : FreeWaves) :
    (Real.cos (u*collisionPhase ν k):ℂ)*((bareCollisionWeight ν i k*h (collisionWaves k i))*
      (bareCollisionWeight ν j k*f (collisionWaves k j)))=
      ((waveSign (collisionSigns i)*waveSign (collisionSigns j)/2:ℝ):ℂ)*
        ∑ σ : Bool,∏ l,pairLegs ν u σ i j h f l (collisionWaves k l) := by
  have q (l : Fin 4) : (bareFrequency ν (0,collisionWaves k l):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'
  simp only [pairLegs,Finset.prod_mul_distrib,Fintype.sum_bool,phase_prod,if_true,
    Bool.false_eq_true,if_false]
  rw [cos_exp,show (1:ℝ)*u*collisionPhase ν k=1*(u*collisionPhase ν k) by ring,
    show (-1:ℝ)*u*collisionPhase ν k=(-1)*(u*collisionPhase ν k) by ring]
  set E1 := Complex.exp (((1*(u*collisionPhase ν k):ℝ):ℂ)*Complex.I)
  set E2 := Complex.exp ((((-1)*(u*collisionPhase ν k):ℝ):ℂ)*Complex.I)
  have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3
  unfold bareCollisionWeight
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.prod_univ_four,collisionSigns,waveSign] <;> field_simp <;> ring

theorem l2n_le {g f : SlabWave → ℂ} (hg : Continuous g) (hf : Continuous f) {B : ℝ}
    (le : ∀ y,‖g y‖ ≤ B*‖f y‖) : l2n hg ≤ B*l2n hf := by
  unfold l2n
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_wave hg).coeFn_toLp,(memLp_wave hf).coeFn_toLp] with y e1 e2
  rw [e1,e2]; exact le y

theorem frequency_ge (p : 0<ν) (y : SlabWave) : ν ≤ bareFrequency ν (0,y) := by
  have s := bare_frequency_square p (0,y)
  have f0 := (bare_frequency_pos p (0,y)).le
  have h (a : WaveCircle) : (fourier 1 a).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have : ν^2 ≤ bareFrequency ν (0,y)^2 := by
    rw [s]; unfold limitingNormalMass
    linarith [h y.1,h y.2.1,h y.2.2]
  by_contra hc; push_neg at hc; nlinarith

theorem pairLegs_cont (p : 0<ν) (u : ℝ) (σ : Bool) (i j : Fin 4) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) (l : Fin 4) : Continuous (pairLegs ν u σ i j h f l) := by
  have c : Continuous (fun y : SlabWave => (bareFrequency ν (0,y):ℂ)) :=
    Complex.continuous_ofReal.comp ((dispersion_cont ν).comp (continuous_const.prodMk continuous_id))
  have nz (y : SlabWave) : (bareFrequency ν (0,y):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'
  unfold pairLegs
  refine (leg_phase_cont ν u _).mul ?_
  split_ifs
  · exact hh.div c nz
  · exact hf.div c nz
  · exact (c.pow 2).inv₀ fun y => pow_ne_zero 2 (nz y)

theorem pairLegs_free (u : ℝ) (σ : Bool) {i j l : Fin 4} (hi : l ≠ i) (hj : l ≠ j) (h f : SlabWave → ℂ) :
    pairLegs ν u σ i j h f l=bareWeightedLeg ν u (sg σ l) := by
  funext y; simp [pairLegs,bareWeightedLeg,hi,hj]

theorem pairLegs_l2 (p : 0<ν) (u : ℝ) (σ : Bool) {i j l : Fin 4} (hl : l=i ∨ l=j) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    l2n (pairLegs_cont p u σ i j hh hf l) ≤ ν⁻¹*(if l=i then l2n hh else l2n hf) := by
  have nz (y : SlabWave) := (bare_frequency_pos p (0,y))
  have key (g : SlabWave → ℂ) (y : SlabWave) :
      ‖legPhase ν u (sg σ l) y*(g y/(bareFrequency ν (0,y):ℂ))‖ ≤ ν⁻¹*‖g y‖ := by
    rw [norm_mul,leg_phase_unit,one_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (nz y),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (nz y) p).2 (frequency_ge p y)) (norm_nonneg _)
  split_ifs with hi
  · subst hi; apply l2n_le; intro y; simp only [pairLegs,if_true]; exact key h y
  · obtain rfl := hl.resolve_left hi
    apply l2n_le; intro y; simp only [pairLegs,hi,if_false,if_true]; exact key f y

theorem pair_fourLeg (u : ℝ) (σ : Bool) (i j : Fin 4) (h f : SlabWave → ℂ) :
    ∫ k,∏ l,pairLegs ν u σ i j h f l (collisionWaves k l) ∂freeLaw=
      fourLeg (pairLegs ν u σ i j h f 0) (pairLegs ν u σ i j h f 1) (pairLegs ν u σ i j h f 2)
        (pairLegs ν u σ i j h f 3) := by
  unfold fourLeg; congr 1; funext k; simp [Fin.prod_univ_four,collisionWaves]

theorem decay_sq {C u : ℝ} (hu : 0≤u) :
    C/dispersionWeight u*(C/dispersionWeight u)=C^2*(1+u)^(-(7:ℝ)/3) := by
  unfold dispersionWeight
  rw [div_mul_div_comm,← Real.rpow_add (by linarith),div_eq_mul_inv,← Real.rpow_neg (by linarith)]
  rw [show -((7:ℝ)/6+7/6)=-(7:ℝ)/3 by norm_num]; ring

/-- **One cross pair at fixed time decays like `(1+u)^{-7/3}`.** -/
theorem pair_time_decay (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ∀ {i j : Fin 4},i ≠ j →
    ∀ {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f),
      ‖∫ k,(Real.cos (u*collisionPhase ν k):ℂ)*((bareCollisionWeight ν i k*h (collisionWaves k i))*
        (bareCollisionWeight ν j k*f (collisionWaves k j))) ∂freeLaw‖ ≤
        C*(1+u)^(-(7:ℝ)/3)*(l2n hh*l2n hf) := by
  obtain ⟨C,cp,hC⟩ := bare_weighted_decay p
  refine ⟨C^2*ν⁻¹*ν⁻¹,by positivity,fun u hu i j hij h f hh hf => ?_⟩
  have wp := dispersion_weight_pos hu
  set S := C/dispersionWeight u
  have hat (s : Bool) (n : RelativeStep) : ‖waveHat (bareWeightedLeg ν u s) n‖ ≤ S := by
    rw [le_div_iff₀ wp,mul_comm]; exact hC u hu s n
  -- one exponential
  have one (σ : Bool) : ‖∫ k,∏ l,pairLegs ν u σ i j h f l (collisionWaves k l) ∂freeLaw‖ ≤
      S*S*(ν⁻¹*l2n hh*(ν⁻¹*l2n hf)) := by
    rw [pair_fourLeg]
    have hc := pairLegs_cont p u σ i j hh hf
    have e := pair_any (G:=pairLegs ν u σ i j h f) hc hij
      (fun l hi hj n => by rw [pairLegs_free u σ hi hj]; exact hat _ n)
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have a := pairLegs_l2 p u σ (i:=i) (j:=j) (l:=i) (Or.inl rfl) hh hf
    have b := pairLegs_l2 p u σ (i:=i) (j:=j) (l:=j) (Or.inr rfl) hh hf
    simp only [if_true,hij.symm,if_false] at a b
    exact mul_le_mul a b (norm_nonneg _) (by have : 0 ≤ l2n hh := norm_nonneg _; positivity)
  have cnt (σ : Bool) : Continuous (fun k : FreeWaves => ∏ l,pairLegs ν u σ i j h f l (collisionWaves k l)) := by
    refine continuous_finset_prod _ fun l _ => (pairLegs_cont p u σ i j hh hf l).comp ?_
    fin_cases l <;> dsimp [collisionWaves] <;> fun_prop
  have int (σ : Bool) := (cnt σ).integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  simp_rw [pair_point p u hij h f,Fintype.sum_bool]
  rw [integral_const_mul,integral_add (int true) (int false)]
  have ws (b : Bool) : |waveSign b|=1 := by cases b <;> simp [waveSign]
  have cn : ‖(((waveSign (collisionSigns i)*waveSign (collisionSigns j)/2:ℝ)):ℂ)‖=1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,ws,ws]; norm_num
  rw [norm_mul,cn]
  have t := norm_add_le (∫ k,∏ l,pairLegs ν u true i j h f l (collisionWaves k l) ∂freeLaw)
    (∫ k,∏ l,pairLegs ν u false i j h f l (collisionWaves k l) ∂freeLaw)
  have := decay_sq (C:=C) hu
  calc _ ≤ 1/2*(S*S*(ν⁻¹*l2n hh*(ν⁻¹*l2n hf))+S*S*(ν⁻¹*l2n hh*(ν⁻¹*l2n hf))) := by
        gcongr; exact t.trans (add_le_add (one true) (one false))
    _ = _ := by rw [show S*S=C/dispersionWeight u*(C/dispersionWeight u) from rfl,this]; ring

end
end SlabHeat3D
