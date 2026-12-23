import SlabHeat3D.Haar205Wrap
import SlabHeat3D.M4FejerHolder
import SlabHeat3D.Haar205Mass

/-!
# M4, le:gr-loc: the sampled torus cube against the infinite lattice, with a rate

The finite (torus) cube symbol `finiteCube205 f` and the infinite-lattice one `haarCube205 f`
at the grid angles agree for a trigonometric polynomial of degree `N` once `2N<n+1` and
`2N<M` (distinct steps stay distinct on the torus: different periodic images do not mix).
The Fejér mean of order `N` of a function that is `1/2`-Hölder in the chord distance is
such a polynomial, `L(12/(N+1))^{1/4}`-close (`fejer_holder`). Hence
`‖finiteCube205 f k-haarCube205 f k‖≤8LK^2(12/(N+1))^{1/4}`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix FejerHolder
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]

theorem resid_eq (a b : ℤ) {d : ℕ} (h : (a-b).natAbs<d) (e : (a:ZMod d)=(b:ZMod d)) : a=b := by
  have z : ((a-b:ℤ):ZMod d)=0 := by rw [Int.cast_sub,e,sub_self]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z) (by simpa using h))

/-- Steps of size `≤N` stay distinct on the torus when `2N<n+1`, `2N<M`. -/
theorem wrap_small {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) (a b : RelativeStep)
    (ha : a.1.natAbs ≤ N ∧ a.2.1.natAbs ≤ N ∧ a.2.2.natAbs ≤ N)
    (hb : b.1.natAbs ≤ N ∧ b.2.1.natAbs ≤ N ∧ b.2.2.natAbs ≤ N)
    (e : wrapStep n M a=wrapStep n M b) : a=b := by
  obtain ⟨x,y,z⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have k := congrArg (ZMod.finEquiv (n+1)) x
  rw [map_intCast,map_intCast] at k
  have d1 : (a.1-b.1).natAbs<n+1 := by omega
  have d2 : (a.2.1-b.2.1).natAbs<M := by omega
  have d3 : (a.2.2-b.2.2).natAbs<M := by omega
  exact Prod.ext (resid_eq _ _ d1 k) (Prod.ext (resid_eq _ _ d2 y) (resid_eq _ _ d3 z))

/-- A constant row term. -/
def constRow (h : RelativeStep) (c : ℂ) : RowTerm := ⟨h,0,fun _ => c,c,tendsto_const_nhds⟩

theorem constRow_symbol (h : RelativeStep) (c : ℂ) (x : PacketPoint) :
    rowSymbol (constRow h c) x=c*stepWave h x.2 := by
  simp [rowSymbol,rowValue,constRow]

def fstep {N : ℕ} (r : FejerIdx3 N) : RelativeStep := (fejerFreq r.1,fejerFreq r.2.1,fejerFreq r.2.2)

theorem fstep_small {N : ℕ} (r : FejerIdx3 N) :
    (fstep r).1.natAbs ≤ N ∧ (fstep r).2.1.natAbs ≤ N ∧ (fstep r).2.2.natAbs ≤ N := by
  have e : ∀ p : FejerPair N,(fejerFreq p).natAbs ≤ N := fun p => by
    unfold fejerFreq; have := p.1.isLt; have := p.2.isLt; omega
  exact ⟨e _,e _,e _⟩

theorem sigma_rows (N : ℕ) {F : SlabWave → ℂ} (hF : Continuous F) (x : PacketPoint) :
    σ N F x.2=∑ r : FejerIdx3 N,rowSymbol (constRow (fstep r) (coef3 N F r)) x := by
  rw [fejer_poly N hF]
  refine sum_congr rfl fun r _ => ?_
  rw [constRow_symbol]; rfl

theorem sigma_bound (N : ℕ) {F : SlabWave → ℂ} (hF : Continuous F) {K : ℝ} (hK : ∀ y,‖F y‖ ≤ K)
    (x : SlabWave) : ‖σ N F x‖ ≤ K := by
  have w := fej3_weight N x
  unfold σ
  refine (norm_integral_le_integral_norm _).trans ?_
  have i1 : Integrable (fun y => fej3 N x y*K) waveLaw := w.integrable.mul_const K
  calc ∫ y,‖(fej3 N x y:ℂ)*F y‖ ∂waveLaw ≤ ∫ y,fej3 N x y*K ∂waveLaw := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) i1
          (Eventually.of_forall fun y => ?_)
        show ‖(fej3 N x y:ℂ)*F y‖ ≤ fej3 N x y*K
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w.nonneg y)]
        exact mul_le_mul_of_nonneg_left (hK y) (w.nonneg y)
    _ = K := by rw [integral_mul_const,w.mass,one_mul]

theorem sigma_cont (N : ℕ) {F : SlabWave → ℂ} (hF : Continuous F) : Continuous (σ N F) := by
  have e : σ N F=fun x => ∑ r : FejerIdx3 N,coef3 N F r*(fourier (fejerFreq r.1) x.1*
      (fourier (fejerFreq r.2.1) x.2.1*fourier (fejerFreq r.2.2) x.2.2)) := funext (fejer_poly N hF)
  rw [e]
  refine continuous_finset_sum _ fun r _ => continuous_const.mul ?_
  exact ((fourier _).continuous.comp continuous_fst).mul
    (((fourier _).continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((fourier _).continuous.comp (continuous_snd.comp continuous_snd)))

/-- **The sampled cube against the infinite lattice, with a rate.** -/
theorem qsample {f : PacketPoint → ℂ} {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hc : Continuous fun k : SlabWave => f (0,k)) (hb : ∀ k,‖f (0,k)‖ ≤ K)
    (hH : ∀ x y,‖f (0,x)-f (0,y)‖ ≤ L*(ch3 x y)^(1/4:ℝ)) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) :
    ‖finiteCube205 f k-haarCube205 f (gridPoint 0 k).2‖ ≤ 2*(L*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*K^2) := by
  set F : SlabWave → ℂ := fun k => f (0,k)
  set g : PacketPoint → ℂ := fun x => σ N F x.2
  set δ := L*(12/((N:ℝ)+1))^(1/4:ℝ)
  have hδ : 0 ≤ δ := by positivity
  have e : ∀ k,‖f (0,k)-g (0,k)‖ ≤ δ := fun k => by
    rw [norm_sub_rev]; exact fejer_holder N hc hL hH k
  have gb : ∀ k,‖g (0,k)‖ ≤ K := fun k => sigma_bound N hc hb k
  have gc : Continuous fun k : SlabWave => g (0,k) := sigma_cont N hc
  have hg : g=fun x => ∑ r : FejerIdx3 N,rowSymbol (constRow (fstep r) (coef3 N F r)) x :=
    funext fun x => sigma_rows N hc x
  have hw : finiteCube205 g k=haarCube205 g (gridPoint 0 k).2 := by
    rw [hg]
    refine wrap_cube205 _ k ?_
    intro a ha b hb' hab
    obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r',-,rfl⟩ := Finset.mem_image.mp hb'
    exact wrap_small hn hM _ _ (fstep_small r) (fstep_small r') hab
  have x := grid_error205 hδ hb gb e k
  have z := haar_error205 hK hδ hc gc hb gb e (gridPoint 0 k).2
  rw [hw] at x
  calc ‖finiteCube205 f k-haarCube205 f (gridPoint 0 k).2‖
      ≤ ‖finiteCube205 f k-haarCube205 g (gridPoint 0 k).2‖+
        ‖haarCube205 g (gridPoint 0 k).2-haarCube205 f (gridPoint 0 k).2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ*(4*K^2)+δ*(4*K^2) := add_le_add x (by rw [norm_sub_rev]; exact z)
    _ = _ := by ring

/-! ### `link205 ν t` is `1/2`-Hölder in the chord distance, with constant `C(1+|t|)` -/

theorem freq_lower {ν : ℝ} (p : 0<ν) (k : SlabWave) : ν ≤ bareFrequency ν (0,k) := by
  have a (x : WaveCircle) : (fourier 1 x).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have u : ν^2≤bareFrequency ν (0,k)^2 := by
    rw [bare_frequency_square p]
    simp only [limitingNormalMass]
    linarith only [a k.1,a k.2.1,a k.2.2]
  exact abs_le_of_sq_le_sq' u (bare_frequency_pos p _).le |>.2

theorem cos_quot {ν t w w' : ℝ} (p : 0<ν) (hw : ν ≤ w) (hw' : ν ≤ w') :
    |Real.cos (t*w)/w^2-Real.cos (t*w')/w'^2| ≤ (|t|/ν^2+2/ν^3)*|w-w'| := by
  have w0 : 0<w := p.trans_le hw
  have w0' : 0<w' := p.trans_le hw'
  have e : Real.cos (t*w)/w^2-Real.cos (t*w')/w'^2=
      (Real.cos (t*w)-Real.cos (t*w'))/w^2+Real.cos (t*w')*((w'-w)*(w'+w)/(w^2*w'^2)) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(Real.cos (t*w)-Real.cos (t*w'))/w^2| ≤ |t|/ν^2*|w-w'| := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<w^2)]
    have c := Real.abs_cos_sub_cos_le (t*w) (t*w')
    rw [← mul_sub,abs_mul] at c
    have : ν^2 ≤ w^2 := by nlinarith
    calc abs (Real.cos (t*w)-Real.cos (t*w'))/w^2 ≤ abs t*abs (w-w')/ν^2 :=
          div_le_div₀ (by positivity) c (by positivity) this
      _ = _ := by ring
  have h2 : |Real.cos (t*w')*((w'-w)*(w'+w)/(w^2*w'^2))| ≤ 2/ν^3*|w-w'| := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<w'+w),
      abs_of_pos (by positivity : (0:ℝ)<w^2*w'^2),abs_sub_comm]
    have c := Real.abs_cos_le_one (t*w')
    have k : (w'+w)/(w^2*w'^2) ≤ 2/ν^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : ν^3 ≤ w*w'^2 := by
        calc ν^3=ν*ν^2 := by ring
          _ ≤ w*w'^2 := mul_le_mul hw (by nlinarith) (by positivity) w0.le
      have a2 : ν^3 ≤ w^2*w' := by
        calc ν^3=ν^2*ν := by ring
          _ ≤ w^2*w' := mul_le_mul (by nlinarith) hw' p.le (by positivity)
      nlinarith
    calc abs (Real.cos (t*w'))*(abs (w-w')*(w'+w)/(w^2*w'^2)) ≤ 1*(abs (w-w')*(2/ν^3)) := by
          rw [mul_div_assoc]
          exact mul_le_mul c (mul_le_mul_of_nonneg_left k (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := by ring
  have := add_le_add h1 h2
  linarith

theorem chord_quarter (a b : WaveCircle) (c : ℝ) (hc : chordSq a b ≤ c) :
    ‖(fourier 1 a:ℂ)-fourier 1 b‖ ≤ 2*c^(1/4:ℝ) := by
  set s := ‖(fourier 1 a:ℂ)-fourier 1 b‖
  have s0 : 0 ≤ s := norm_nonneg _
  have s2 : s ≤ 2 := (norm_sub_le _ _).trans (by simp [Circle.norm_coe]; norm_num)
  have hs : s^2 ≤ c := hc
  set u := (s^2)^(1/4:ℝ)
  have u0 : 0 ≤ u := by positivity
  have u4 : u^4=s^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have su : s ≤ 2*u := by
    by_contra h
    push Not at h
    have h4 := pow_lt_pow_left₀ h (by positivity) (by norm_num : (4:ℕ)≠0)
    have : (2*u)^4=16*s^2 := by rw [mul_pow,u4]; norm_num
    rw [this] at h4
    have q2 : s^2 ≤ 4 := by nlinarith
    have : s^4 ≤ 4*s^2 := by
      calc s^4=s^2*s^2 := by ring
        _ ≤ 4*s^2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg s)
    nlinarith [sq_nonneg s]
  have uc : u ≤ c^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  linarith

theorem re_diff (a b : WaveCircle) :
    |(fourier 1 a:ℂ).re-(fourier 1 b:ℂ).re| ≤ ‖(fourier 1 a:ℂ)-fourier 1 b‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

theorem freq_sq_diff {ν : ℝ} (p : 0<ν) (x y : SlabWave) :
    |bareFrequency ν (0,x)^2-bareFrequency ν (0,y)^2| ≤ 12*(ch3 x y)^(1/4:ℝ) := by
  rw [bare_frequency_square p,bare_frequency_square p]
  simp only [limitingNormalMass]
  have c0 := fun a b : WaveCircle => (show 0 ≤ chordSq a b from sq_nonneg _)
  have h1 := chord_quarter x.1 y.1 (ch3 x y) (by unfold ch3; linarith [c0 x.2.1 y.2.1,c0 x.2.2 y.2.2])
  have h2 := chord_quarter x.2.1 y.2.1 (ch3 x y) (by unfold ch3; linarith [c0 x.1 y.1,c0 x.2.2 y.2.2])
  have h3 := chord_quarter x.2.2 y.2.2 (ch3 x y) (by unfold ch3; linarith [c0 x.2.1 y.2.1,c0 x.1 y.1])
  have r1 := abs_le.mp ((re_diff x.1 y.1).trans h1)
  have r2 := abs_le.mp ((re_diff x.2.1 y.2.1).trans h2)
  have r3 := abs_le.mp ((re_diff x.2.2 y.2.2).trans h3)
  rw [abs_le]; constructor <;> linarith [r1.1,r1.2,r2.1,r2.2,r3.1,r3.2]

/-- **`link205 ν t` is Hölder in the angle** with constant `6(|t|/ν²+2/ν³)/ν`. -/
theorem link_holder {ν : ℝ} (p : 0<ν) (t : ℝ) (x y : SlabWave) :
    ‖link205 ν t (0,x)-link205 ν t (0,y)‖ ≤ 6*(|t|/ν^2+2/ν^3)/ν*(ch3 x y)^(1/4:ℝ) := by
  set w := bareFrequency ν (0,x)
  set w' := bareFrequency ν (0,y)
  have hw := freq_lower p x
  have hw' := freq_lower p y
  rw [link_cos205 p,link_cos205 p]
  have e : (Real.cos (t*w):ℂ)/(w:ℂ)^2-(Real.cos (t*w'):ℂ)/(w':ℂ)^2=
      ((Real.cos (t*w)/w^2-Real.cos (t*w')/w'^2 : ℝ) : ℂ) := by push_cast; ring
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  refine (cos_quot p hw hw').trans ?_
  have hs : |w-w'| ≤ |w^2-w'^2|/(2*ν) := by
    rw [le_div_iff₀ (by positivity),show w^2-w'^2=(w-w')*(w+w') by ring,abs_mul,
      abs_of_pos (by linarith : (0:ℝ)<w+w')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hq := freq_sq_diff p x y
  have hA : 0 ≤ |t|/ν^2+2/ν^3 := by positivity
  calc (|t|/ν^2+2/ν^3)*|w-w'| ≤ (|t|/ν^2+2/ν^3)*(12*(ch3 x y)^(1/4:ℝ)/(2*ν)) :=
        mul_le_mul_of_nonneg_left (hs.trans (div_le_div_of_nonneg_right hq (by positivity))) hA
    _ = _ := by field_simp; ring

/-- **The sampled torus cube against the infinite lattice**, uniformly in the grid point:
`‖gridCube205 ν t k-h205 ν t k‖≤C_ν(1+|t|)(N+1)^{-1/4}` once `2N<n+1`, `2N<M`. -/
theorem cube_rate {ν : ℝ} (p : 0<ν) (t : ℝ) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) (k : SlabGrid n M) :
    ‖gridCube205 ν t k-h205 ν t (gridPoint 0 k).2‖ ≤
      2*(6*(|t|/ν^2+2/ν^3)/ν*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(1/ν^2)^2) :=
  qsample (by positivity) (by positivity) ((link_cont205 p).comp (Continuous.prodMk continuous_const continuous_id))
    (link_bound205 p t) (link_holder p t) hn hM k

end

end SlabHeat3D.EulerSum
