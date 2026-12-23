import SlabHeat3D.FejerWeight
import SlabHeat3D.LocalCoefficient
namespace SlabHeat3D.FejerHolder
open Finset MeasureTheory Set Filter PacketTopology SlabHeat3D
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- Product Fejér kernel of order `N` in the three angular variables. -/
def fej3 (N : ℕ) (x y : SlabWave) : ℝ :=
  fejerKernel N x.1 y.1*(fejerKernel N x.2.1 y.2.1*fejerKernel N x.2.2 y.2.2)

/-- Sum of the three squared character chords. -/
def ch3 (x y : SlabWave) : ℝ :=
  chordSq x.1 y.1+(chordSq x.2.1 y.2.1+chordSq x.2.2 y.2.2)

/-- Fejér mean of order `N` on the three-torus. -/
def σ (N : ℕ) (F : SlabWave → ℂ) (x : SlabWave) : ℂ :=
  ∫ y,(fej3 N x y:ℂ)*F y ∂waveLaw

theorem fej3_weight (N : ℕ) (x : SlabWave) :
    FejerWeight waveLaw (fej3 N x) (ch3 x) (12/((N:ℝ)+1)) := by
  have h := (wave_fejer_weight N x.1).prod
    ((wave_fejer_weight N x.2.1).prod (wave_fejer_weight N x.2.2))
  rw [show 12/((N:ℝ)+1)=4/(N+1)+(4/(N+1)+4/(N+1)) by ring]
  exact h

theorem fej3_cont (N : ℕ) (x : SlabWave) : Continuous (fej3 N x) := by
  unfold fej3
  exact ((fejer_cont N x.1).comp continuous_fst).mul
    (((fejer_cont N x.2.1).comp (continuous_fst.comp continuous_snd)).mul
      ((fejer_cont N x.2.2).comp (continuous_snd.comp continuous_snd)))

theorem slab_cont_integrable {f : SlabWave → ℂ} (h : Continuous f) : Integrable f waveLaw :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Tangent-line form of the concavity of `t ↦ t^{1/4}`. -/
theorem quarter_tangent {a s : ℝ} (ha : 0≤a) (hs : 0<s) :
    a^(1/4:ℝ)≤3/4*s+1/4*(a/s^3) := by
  have g := Real.geom_mean_le_arith_mean2_weighted (w₁:=3/4) (w₂:=1/4) (p₁:=s) (p₂:=a/s^3)
    (by norm_num) (by norm_num) hs.le (by positivity) (by norm_num)
  have e : (s^3)^(1/4:ℝ)=s^(3/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs.le]; norm_num
  rw [Real.div_rpow ha (by positivity),e] at g
  have p : 0<s^(3/4:ℝ) := Real.rpow_pos_of_pos hs _
  calc a^(1/4:ℝ)=s^(3/4:ℝ)*(a^(1/4:ℝ)/s^(3/4:ℝ)) := by field_simp
    _≤_ := g

/-- Hölder–Fejér approximation on the three-torus.  With only the second chord
moment of the Fejér kernel available (`fej3_weight`), the concavity of `t^{1/4}`
gives the rate `N^{-1/4}` for a function that is `1/2`-Hölder in the chord
distance (the paper's "half-moment" route would give `N^{-1/2}`). -/
theorem fejer_holder (N : ℕ) {F : SlabWave → ℂ} {L : ℝ} (hF : Continuous F) (hL : 0≤L)
    (hH : ∀ x y,‖F x-F y‖≤L*(ch3 x y)^(1/4:ℝ)) (x : SlabWave) :
    ‖σ N F x-F x‖≤L*(12/((N:ℝ)+1))^(1/4:ℝ) := by
  have w := fej3_weight N x
  set b : ℝ := 12/((N:ℝ)+1)
  have hb : 0<b := by positivity
  set s : ℝ := b^(1/4:ℝ)
  have hs : 0<s := Real.rpow_pos_of_pos hb _
  have s4 : s^3*s=b := by
    rw [← pow_succ,← Real.rpow_natCast,← Real.rpow_mul hb.le]; norm_num
  have Kc : Continuous fun y => (fej3 N x y:ℂ) := Complex.continuous_ofReal.comp (fej3_cont N x)
  have i1 : Integrable (fun y => (fej3 N x y:ℂ)*F y) waveLaw := slab_cont_integrable (Kc.mul hF)
  have i2 : Integrable (fun y => (fej3 N x y:ℂ)*F x) waveLaw :=
    slab_cont_integrable (Kc.mul continuous_const)
  have m : (∫ y,(fej3 N x y:ℂ)*F x ∂waveLaw)=F x := by
    rw [integral_mul_const,integral_complex_ofReal,w.mass]; simp
  have d : σ N F x-F x=∫ y,(fej3 N x y:ℂ)*(F y-F x) ∂waveLaw := by
    simp_rw [mul_sub]; rw [integral_sub i1 i2,m,σ]
  rw [d]
  have ig : Integrable (fun y => L*(3/4*s*fej3 N x y+1/4/s^3*(fej3 N x y*ch3 x y))) waveLaw :=
    ((w.integrable.const_mul _).add (w.moment.const_mul _)).const_mul _
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ig
    (Eventually.of_forall fun y => ?_)).trans ?_
  · simp only
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (w.nonneg y)]
    have c0 : 0≤ch3 x y := by unfold ch3 chordSq; positivity
    have t := quarter_tangent c0 hs
    have K0 := w.nonneg y
    have sy : ch3 y x=ch3 x y := by unfold ch3 chordSq; simp only [norm_sub_rev]
    have hy := hH y x
    rw [sy] at hy
    calc fej3 N x y*‖F y-F x‖≤fej3 N x y*(L*(3/4*s+1/4*(ch3 x y/s^3))) :=
          mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left t hL)) K0
      _ = _ := by ring
  · rw [integral_const_mul,integral_add (w.integrable.const_mul _) (w.moment.const_mul _),
      integral_const_mul,integral_const_mul,w.mass]
    have := w.small
    have h3 : 0<s^3 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hL
    calc 3/4*s*1+1/4/s^3*(∫ y,fej3 N x y*ch3 x y ∂waveLaw)≤3/4*s*1+1/4/s^3*b := by gcongr
      _ = s := by rw [← s4]; field_simp; ring

/-- Index set of the product Fejér expansion: `(N+1)^6` triples of pairs. -/
abbrev FejerIdx3 (N : ℕ) := FejerPair N × FejerPair N × FejerPair N

/-- Product character attached to an index; its frequencies satisfy `|fejerFreq| ≤ N`. -/
def wave3 {N : ℕ} (r : FejerIdx3 N) (x : SlabWave) : ℂ :=
  fourier (fejerFreq r.1) x.1*(fourier (fejerFreq r.2.1) x.2.1*fourier (fejerFreq r.2.2) x.2.2)

/-- Coefficient of `wave3 r` in the Fejér mean. -/
def coef3 (N : ℕ) (F : SlabWave → ℂ) (r : FejerIdx3 N) : ℂ :=
  (∫ y,F y*conj (fourier (fejerFreq r.1) y.1*(fourier (fejerFreq r.2.1) y.2.1*
    fourier (fejerFreq r.2.2) y.2.2)) ∂waveLaw)/((N:ℂ)+1)^3

theorem triple_sum_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → ℂ) (g : B → ℂ) (h : C → ℂ) :
    (∑ a,f a)*((∑ b,g b)*∑ c,h c)=∑ r : A × B × C,f r.1*(g r.2.1*h r.2.2) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type,Finset.sum_mul_sum,Finset.mul_sum]

theorem fej3_expand (N : ℕ) (x y : SlabWave) :
    (fej3 N x y:ℂ)=∑ r : FejerIdx3 N,wave3 r x*(conj (wave3 r y)/((N:ℂ)+1)^3) := by
  rw [fej3,Complex.ofReal_mul,Complex.ofReal_mul,fejer_expand,fejer_expand,fejer_expand,
    triple_sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [wave3,map_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem wave3_cont {N : ℕ} (r : FejerIdx3 N) : Continuous (wave3 r) := by
  unfold wave3
  exact ((fourier _).continuous.comp continuous_fst).mul
    (((fourier _).continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((fourier _).continuous.comp (continuous_snd.comp continuous_snd)))

theorem wave3_norm {N : ℕ} (r : FejerIdx3 N) (x : SlabWave) : ‖wave3 r x‖=1 := by
  simp only [wave3,norm_mul,wave_unit,mul_one]

theorem fejer_freq_le {N : ℕ} (r : FejerPair N) : abs (fejerFreq r)≤N := by
  have h1 := r.1.isLt; have h2 := r.2.isLt
  unfold fejerFreq; rw [abs_le]; constructor <;> omega

/-- The Fejér mean is the trigonometric polynomial with coefficients `coef3`. -/
theorem fejer_poly (N : ℕ) {F : SlabWave → ℂ} (hF : Continuous F) (x : SlabWave) :
    σ N F x=∑ r : FejerIdx3 N,coef3 N F r*(fourier (fejerFreq r.1) x.1*
      (fourier (fejerFreq r.2.1) x.2.1*fourier (fejerFreq r.2.2) x.2.2)) := by
  simp_rw [σ,fej3_expand,Finset.sum_mul]
  rw [integral_finset_sum _ (fun r _ => slab_cont_integrable (by
    have := wave3_cont r
    fun_prop))]
  refine sum_congr rfl fun r _ => ?_
  calc _ = ∫ a,(wave3 r x/((N:ℂ)+1)^3)*(F a*conj (wave3 r a)) ∂waveLaw := by
        congr 1; ext a; ring
    _ = _ := by rw [integral_const_mul]; simp only [coef3,wave3]; ring

theorem coef3_bound (N : ℕ) {F : SlabWave → ℂ} {B : ℝ} (hB : ∀ y,‖F y‖≤B)
    (r : FejerIdx3 N) : ‖coef3 N F r‖≤B/((N:ℝ)+1)^3 := by
  rw [coef3,norm_div,norm_pow]
  have e : ‖(N:ℂ)+1‖=(N:ℝ)+1 := by
    rw [show (N:ℂ)+1=((N+1:ℕ):ℂ) by push_cast; ring,Complex.norm_natCast]; push_cast; ring
  rw [e]
  gcongr
  refine (norm_integral_le_of_norm_le_const (C:=B) (Eventually.of_forall fun y => ?_)).trans_eq
    (by simp)
  rw [norm_mul,Complex.norm_conj,← wave3,wave3_norm,mul_one]
  exact hB y

end
end SlabHeat3D.FejerHolder
