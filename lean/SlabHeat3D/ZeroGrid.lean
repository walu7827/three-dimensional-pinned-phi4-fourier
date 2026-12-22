import SlabHeat3D.ZeroRiemann
import SlabHeat3D.FibreFourier

/-! # M3, Lemma le:return-positive: the grid return on fibres of total momentum

Paper (proof of Lemma le:return-positive): "the normalizations of the two
ascents give probability weights for both the kernel and the free sum.
Hence the cross part is a Riemann sum of a continuous kernel".

On the periodic grid the opposite-to-opposite return splits over the total
momentum `p` of the two legs; the fibre at `p` acts on `f_p(k)=pol(k,p-k)`.
The symbol of `Z⊙Z` is the grid self-convolution of the link symbol
`cos(tΩ)/Ω²` with probability weights, and the cube symbol is real and even.
At `p=0` the fibre function is real, and the fibre form becomes a real
multiplication by `ĥ_t cos(tΩ)` plus a kernel with the cosines
`cos(t(Ω(k)∓Ω(k')))` against `sqSym(k∓k')`.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix MeasureTheory
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "V" => slabVolume n M
local notation "χ" => slabChar

theorem grid_angle_add {N : ℕ} [NeZero N] (a b : ZMod N) : gridAngle (a+b)=gridAngle a+gridAngle b := by
  have e : fourier 1 (gridAngle (a+b))=fourier 1 (gridAngle a+gridAngle b) := by
    have h1 := grid_character (a+b) 1
    have h2 := grid_character a 1
    have h3 := grid_character b 1
    rw [fourier_one] at h1 h2 h3 ⊢
    rw [fourier_one,AddCircle.toCircle_add,Circle.coe_mul,← h1,← h2,← h3]
    simp [AddChar.map_add_eq_mul]
  rw [fourier_one,fourier_one,Subtype.coe_inj] at e
  exact AddCircle.injective_toCircle (by positivity) e

/-- The wave vector of a grid momentum. -/
abbrev wpt (k : SlabGrid n M) : SlabWave := (gridPoint 0 k).2

theorem wpt_add (k l : SlabGrid n M) : wpt (k+l)=wpt k+wpt l := by
  simp [wpt,gridPoint,grid_angle_add]

theorem wpt_neg (k : SlabGrid n M) : wpt (-k)=-wpt k := by
  simp [wpt,gridPoint,bare_grid_angle_neg]

theorem wpt_sub (k l : SlabGrid n M) : wpt (k-l)=wpt k-wpt l := by
  rw [sub_eq_add_neg,wpt_add,wpt_neg,← sub_eq_add_neg]

theorem gridFreq_wpt (ν : ℝ) (k : SlabGrid n M) : gridFreq ν k=bareFrequency ν (0,wpt k) := rfl

/-- **The symbol of `Z⊙Z` is a grid self-convolution with probability weights.** -/
theorem sqSym_conv (ν t : ℝ) (m : SlabGrid n M) :
    sqSym ν t m=(V:ℂ)⁻¹*∑ k,link205 ν t (gridPoint 0 k)*link205 ν t (gridPoint 0 (m-k)) := by
  set g : SlabGrid n M → ℂ := fun k => link205 ν t (gridPoint 0 k)
  have hv : (V:ℂ)≠0 := vol_ne
  have h1 (z : I) : χ m (-z)*bareGridLine 0 (link205 ν t) z^2=
      (V:ℂ)⁻¹^2*∑ k,∑ l,g k*g l*χ (k+l-m) z := by
    unfold bareGridLine
    rw [div_pow,sq,Finset.sum_mul_sum,Finset.mul_sum]
    simp_rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sub_eq_add_neg,char_add_wave,char_add_wave,char_neg_wave]
    simp only [g]
    field_simp
  unfold sqSym
  simp_rw [h1]
  rw [← Finset.mul_sum,Finset.sum_comm]
  have h2 (k : SlabGrid n M) : ∑ z : I,∑ l,g k*g l*χ (k+l-m) z=(V:ℂ)*(g k*g (m-k)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,char_sum_site]
    rw [Finset.sum_eq_single (m-k)]
    · rw [if_pos (by abel)]; ring
    · intro l _ hl
      rw [if_neg]; · ring
      intro e; apply hl; rw [← sub_eq_zero]; rw [← e]; abel
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  rw [← Finset.mul_sum,← mul_assoc,sq,mul_assoc ((V:ℂ)⁻¹),inv_mul_cancel₀ hv,mul_one]

/-! ## Realness and evenness of the grid symbols -/

theorem link_grid {ν : ℝ} (p : 0<ν) (t : ℝ) (k : SlabGrid n M) :
    link205 ν t (gridPoint 0 k)=(Real.cos (t*gridFreq ν k):ℂ)/(gridFreq ν k:ℂ)^2 :=
  link_cos205 p t (wpt k)

theorem link_grid_neg {ν : ℝ} (p : 0<ν) (t : ℝ) (k : SlabGrid n M) :
    link205 ν t (gridPoint 0 (-k))=link205 ν t (gridPoint 0 k) := by
  rw [link_grid p,link_grid p,gridFreq_neg]

theorem link_grid_conj {ν : ℝ} (p : 0<ν) (t : ℝ) (k : SlabGrid n M) :
    conj (link205 ν t (gridPoint 0 k))=link205 ν t (gridPoint 0 k) := by
  rw [link_grid p,map_div₀,map_pow,Complex.conj_ofReal,Complex.conj_ofReal]

theorem sum_char_neg {g : SlabGrid n M → ℂ} (hg : ∀ k,g (-k)=g k) (z : I) :
    ∑ k,χ k (-z)*g k=∑ k,χ k z*g k := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
  simp only [Equiv.neg_apply,char_neg_wave,hg]

theorem line_neg {ν : ℝ} (p : 0<ν) (t : ℝ) (z : I) :
    bareGridLine 0 (link205 ν t) (-z)=bareGridLine 0 (link205 ν t) z := by
  unfold bareGridLine
  rw [sum_char_neg (g:=fun k => link205 ν t (gridPoint 0 k)) (link_grid_neg p t)]

theorem line_conj {ν : ℝ} (p : 0<ν) (t : ℝ) (z : I) :
    conj (bareGridLine 0 (link205 ν t) z)=bareGridLine 0 (link205 ν t) z := by
  unfold bareGridLine
  rw [map_div₀,map_sum,Complex.conj_ofReal]
  simp only [map_mul,slab_char_conj,link_grid_conj p]
  rw [sum_char_neg (g:=fun k => link205 ν t (gridPoint 0 k)) (link_grid_neg p t)]

/-- Symbols of even site functions are real and even. -/
theorem symbol_even {h : I → ℂ} (he : ∀ z,h (-z)=h z) (k : SlabGrid n M) :
    ∑ z,χ (-k) (-z)*h z=∑ z,χ k (-z)*h z := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun z => ?_
  simp only [Equiv.neg_apply,char_neg_wave,neg_neg,he]

theorem symbol_real {h : I → ℂ} (he : ∀ z,h (-z)=h z) (hr : ∀ z,conj (h z)=h z) (k : SlabGrid n M) :
    conj (∑ z,χ k (-z)*h z)=∑ z,χ k (-z)*h z := by
  rw [map_sum]
  simp only [map_mul,slab_char_conj,neg_neg,hr]
  have := symbol_even he k
  simp only [char_neg_wave,neg_neg] at this
  exact this

theorem gridCube_neg {ν : ℝ} (p : 0<ν) (t : ℝ) (k : SlabGrid n M) :
    gridCube205 ν t (-k)=gridCube205 ν t k :=
  symbol_even (h:=fun z => bareGridLine 0 (link205 ν t) z^3) (fun z => by simp only [line_neg p]) k

theorem gridCube_conj {ν : ℝ} (p : 0<ν) (t : ℝ) (k : SlabGrid n M) :
    conj (gridCube205 ν t k)=gridCube205 ν t k :=
  symbol_real (h:=fun z => bareGridLine 0 (link205 ν t) z^3) (fun z => by simp only [line_neg p])
    (fun z => by simp only [map_pow,line_conj p]) k

theorem sqSym_neg {ν : ℝ} (p : 0<ν) (t : ℝ) (m : SlabGrid n M) : sqSym ν t (-m)=sqSym ν t m :=
  symbol_even (h:=fun z => bareGridLine 0 (link205 ν t) z^2) (fun z => by simp only [line_neg p]) m

/-! ## Fibres of total momentum -/

theorem reindex2 {G : Type*} [AddCommGroup G] [Fintype G] (F : G → G → ℂ) :
    ∑ k,∑ q,F k q=∑ p,∑ k,F k (p-k) := by
  calc ∑ k,∑ q,F k q=∑ k,∑ p,F k (p-k) := Finset.sum_congr rfl fun k _ =>
          (Fintype.sum_equiv (Equiv.subRight k) (fun p => F k (p-k)) (fun q => F k q) fun p => rfl).symm
    _ = _ := Finset.sum_comm

theorem reindex3 {G : Type*} [AddCommGroup G] [Fintype G] (F : G → G → G → ℂ) :
    ∑ m,∑ k,∑ q,F m k q=∑ p,∑ k,∑ k',F (k-k') k (p-k) := by
  calc ∑ m,∑ k,∑ q,F m k q=∑ k,∑ m,∑ q,F m k q := Finset.sum_comm
    _ = ∑ k,∑ q,∑ m,F m k q := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k,∑ q,∑ k',F (k-k') k q := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ =>
          (Fintype.sum_equiv (Equiv.subLeft k) (fun k' => F (k-k') k q) (fun m => F m k q) fun k' => rfl).symm
    _ = ∑ k,∑ p,∑ k',F (k-k') k (p-k) := Finset.sum_congr rfl fun k _ =>
          (Fintype.sum_equiv (Equiv.subRight k) (fun p => ∑ k',F (k-k') k (p-k)) (fun q => ∑ k',F (k-k') k q)
            fun p => rfl).symm
    _ = _ := Finset.sum_comm

/-- The fibre function at total momentum `p`: the legs carry `k` and `p-k`. -/
def fib (Y : Matrix J J ℝ) (p k : SlabGrid n M) : ℂ := pol Y k (p-k)

theorem fib_conj {Y : Matrix J J ℝ} (s : Yᵀ=Y) (k : SlabGrid n M) : conj (fib Y 0 k)=fib Y 0 k := by
  simp only [fib,pol_cj s,zero_sub,neg_neg]

/-- **The return on one fibre of total momentum.** -/
def fibreForm (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) : ℝ :=
  24*((V:ℂ)⁻¹^2*∑ k,gridCube205 ν t (p-k)*eSym ν t k*conj (g k)*f k).re+
  72*(-(4:ℂ)⁻¹*(V:ℂ)⁻¹^3*∑ k,∑ k',sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹*
    (eSym ν t k'*f k'-conj (eSym ν t k')*f (p-k'))*
    conj (eSym ν t (p-k)*g k-conj (eSym ν t (p-k))*g (p-k)))).re

/-- **The bare periodic return splits over fibres of total momentum.** -/
theorem bare_form_fibres {ν : ℝ} (p : 0<ν) (t : ℝ) {X Y : Matrix J J ℝ} (sX : Xᵀ=X) (sY : Yᵀ=Y) :
    bareForm ν t (oppPart X) (oppPart Y)=∑ p,fibreForm ν t p (fib X p) (fib Y p) := by
  rw [bare_form_fourier p t sX sY]
  unfold fibreForm
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Complex.re_sum,← Complex.re_sum,
    ← Finset.mul_sum,← Finset.mul_sum]
  congr 4
  · rw [reindex2 (fun k q => gridCube205 ν t q*eSym ν t k*conj (pol X k q)*pol Y k q)]
    rfl
  · simp_rw [Finset.mul_sum]
    rw [reindex3 (fun m k q => sqSym ν t m*((gridFreq ν (k-m):ℂ)⁻¹*(gridFreq ν q:ℂ)⁻¹*
          (eSym ν t (k-m)*pol Y (k-m) (q+m)-conj (eSym ν t (k-m))*pol Y (q+m) (k-m))*
          conj (eSym ν t q*pol X k q-conj (eSym ν t q)*pol X q k)))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e1 : k-(k-k')=k' := sub_sub_cancel k k'
    have e2 : p-k+(k-k')=p-k' := by abel
    have e3 : p-(p-k')=k' := sub_sub_cancel p k'
    have e4 : p-(p-k)=k := sub_sub_cancel p k
    simp only [fib,e1,e2,e3,e4]

/-! ## The fibre at total momentum zero -/

theorem eSym_eq (ν t : ℝ) (k : SlabGrid n M) :
    eSym ν t k=(Real.cos (t*gridFreq ν k):ℂ)+(Real.sin (t*gridFreq ν k):ℂ)*Complex.I := by
  rw [eSym,mul_comm,Complex.ofReal_cos,Complex.ofReal_sin,← Complex.exp_mul_I]; push_cast; ring_nf

theorem eSym_conj (ν t : ℝ) (k : SlabGrid n M) :
    conj (eSym ν t k)=(Real.cos (t*gridFreq ν k):ℂ)-(Real.sin (t*gridFreq ν k):ℂ)*Complex.I := by
  rw [eSym_eq,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]; ring

theorem eSym_cos_sub (ν t : ℝ) (a b : SlabGrid n M) :
    eSym ν t a*conj (eSym ν t b)+conj (eSym ν t a)*eSym ν t b=
      2*(Real.cos (t*(gridFreq ν b-gridFreq ν a)):ℂ) := by
  rw [show t*(gridFreq ν b-gridFreq ν a)=t*gridFreq ν b-t*gridFreq ν a by ring,Real.cos_sub,
    eSym_conj,eSym_conj,eSym_eq,eSym_eq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  linear_combination (-2*(Real.sin (t*gridFreq ν a):ℂ)*(Real.sin (t*gridFreq ν b):ℂ))*Complex.I_sq

theorem eSym_cos_add (ν t : ℝ) (a b : SlabGrid n M) :
    eSym ν t a*eSym ν t b+conj (eSym ν t a)*conj (eSym ν t b)=
      2*(Real.cos (t*(gridFreq ν a+gridFreq ν b)):ℂ) := by
  rw [show t*(gridFreq ν a+gridFreq ν b)=t*gridFreq ν a+t*gridFreq ν b by ring,Real.cos_add,
    eSym_conj,eSym_conj,eSym_eq,eSym_eq,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
  linear_combination (2*(Real.sin (t*gridFreq ν a):ℂ)*(Real.sin (t*gridFreq ν b):ℂ))*Complex.I_sq

theorem sum_neg_l {G : Type*} [AddCommGroup G] [Fintype G] (F : G → G → ℂ) :
    ∑ k,∑ k',F (-k) k'=∑ k,∑ k',F k k' :=
  Fintype.sum_equiv (Equiv.neg G) (fun k => ∑ k',F (-k) k') (fun k => ∑ k',F k k') fun _ => rfl

theorem sum_neg_r {G : Type*} [AddCommGroup G] [Fintype G] (F : G → G → ℂ) :
    ∑ k,∑ k',F k (-k')=∑ k,∑ k',F k k' :=
  Finset.sum_congr rfl fun k _ =>
    Fintype.sum_equiv (Equiv.neg G) (fun k' => F k (-k')) (fun k' => F k k') fun _ => rfl

/-- **The cross part of the zero fibre**: the four sign patterns of the two legs combine into the
cosines `cos(t(Ω(k)∓Ω(k')))` against `sqSym(k∓k')`. -/
theorem cross_zero {ν : ℝ} (p : 0<ν) (t : ℝ) (g f : SlabGrid n M → ℂ) :
    ∑ k,∑ k',sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (0-k):ℂ)⁻¹*
      (eSym ν t k'*f k'-conj (eSym ν t k')*f (0-k'))*
      conj (eSym ν t (0-k)*g k-conj (eSym ν t (0-k))*g (0-k)))=
    ∑ k,∑ k',2*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹*
      (sqSym ν t (k-k')*Real.cos (t*(gridFreq ν k-gridFreq ν k'))-
        sqSym ν t (k+k')*Real.cos (t*(gridFreq ν k+gridFreq ν k'))))*conj (g k)*f k' := by
  set e := eSym ν t
  set w : SlabGrid n M → ℂ := fun k => (gridFreq ν k:ℂ)⁻¹
  set T1 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k*w k')*(e k'*conj (e k))*(f k'*conj (g k))
  set T2 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k*w k')*(e k'*e k)*(f k'*conj (g (-k)))
  set T3 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k*w k')*(conj (e k')*conj (e k))*(f (-k')*conj (g k))
  set T4 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k*w k')*(conj (e k')*e k)*(f (-k')*conj (g (-k)))
  have wn (k : SlabGrid n M) : w (-k)=w k := by simp only [w,gridFreq_neg]
  have en (k : SlabGrid n M) : e (-k)=e k := eSym_neg ν t k
  have hT : ∀ k k',sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (0-k):ℂ)⁻¹*
      (e k'*f k'-conj (e k')*f (0-k'))*conj (e (0-k)*g k-conj (e (0-k))*g (0-k)))=
      T1 k k'-T2 k k'-T3 k k'+T4 k k' := fun k k' => by
    simp only [zero_sub,T1,T2,T3,T4]
    rw [show (gridFreq ν (-k):ℂ)⁻¹=w k from wn k,en,map_sub,map_mul,map_mul,Complex.conj_conj]
    simp only [w]; ring
  simp_rw [hT,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← sum_neg_l T2,← sum_neg_r T3,← sum_neg_r T4,← sum_neg_l (fun k k' => T4 k (-k'))]
  simp_rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  simp only [T1,T2,T3,T4,neg_neg,wn,en]
  have s1 : sqSym ν t (-k-k')=sqSym ν t (k+k') := by
    rw [show -k-k'=-(k+k') by abel,sqSym_neg p]
  have s2 : sqSym ν t (k- -k')=sqSym ν t (k+k') := by rw [sub_neg_eq_add]
  have s3 : sqSym ν t (-k- -k')=sqSym ν t (k-k') := by
    rw [show -k- -k'=-(k-k') by abel,sqSym_neg p]
  rw [s1,s2,s3]
  have c1 := eSym_cos_sub ν t k' k
  have c2 := eSym_cos_add ν t k' k
  rw [add_comm (gridFreq ν k') (gridFreq ν k)] at c2
  simp only [w]
  linear_combination (sqSym ν t (k-k')*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹)*(f k'*conj (g k)))*c1-
    (sqSym ν t (k+k')*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹)*(f k'*conj (g k)))*c2

/-- The grid multiplier of the zero fibre. -/
def gMul (ν t : ℝ) (k : SlabGrid n M) : ℂ := 6*gridCube205 ν t k*Real.cos (t*gridFreq ν k)

/-- The grid kernel of the zero fibre. -/
def gKer (ν t : ℝ) (k k' : SlabGrid n M) : ℂ :=
  -9*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹*
    (sqSym ν t (k-k')*Real.cos (t*(gridFreq ν k-gridFreq ν k'))-
      sqSym ν t (k+k')*Real.cos (t*(gridFreq ν k+gridFreq ν k'))))

/-- The zero-fibre form as grid sums with probability weights. -/
def zeroGridForm (ν t : ℝ) (g f : SlabGrid n M → ℂ) : ℂ :=
  (V:ℂ)⁻¹*∑ k,conj (g k)*(gMul ν t k*f k)+(V:ℂ)⁻¹*∑ k,conj (g k)*((V:ℂ)⁻¹*∑ k',gKer ν t k k'*f k')

theorem real_of_conj {z : ℂ} (h : conj z=z) : ((z.re:ℝ):ℂ)=z := Complex.conj_eq_iff_re.mp h

/-- **The fibre at total momentum zero**: for real fibre functions, the return is a real
multiplication by `6ĥ_t cos(tΩ)` plus the cosine kernel, with the factor `4/V`. -/
theorem fibreForm_zero {ν : ℝ} (p : 0<ν) (t : ℝ) (g f : SlabGrid n M → ℂ)
    (hg : ∀ k,conj (g k)=g k) (hf : ∀ k,conj (f k)=f k) :
    fibreForm ν t 0 g f=(4*(V:ℂ)⁻¹*zeroGridForm ν t g f).re := by
  have hv : (V:ℂ)≠0 := vol_ne
  unfold fibreForm zeroGridForm
  rw [cross_zero p t g f]
  have m1 : (24*((V:ℂ)⁻¹^2*∑ k,gridCube205 ν t (0-k)*eSym ν t k*conj (g k)*f k).re:ℝ)=
      (4*(V:ℂ)⁻¹*((V:ℂ)⁻¹*∑ k,conj (g k)*(gMul ν t k*f k))).re := by
    have e1 : (4*(V:ℂ)⁻¹*((V:ℂ)⁻¹*∑ k,conj (g k)*(gMul ν t k*f k)))=
        (((4*V⁻¹^2:ℝ)):ℂ)*∑ k,conj (g k)*(gMul ν t k*f k) := by push_cast; ring
    have e2 : ((V:ℂ)⁻¹^2*∑ k,gridCube205 ν t (0-k)*eSym ν t k*conj (g k)*f k)=
        (((V⁻¹^2:ℝ)):ℂ)*∑ k,gridCube205 ν t (0-k)*eSym ν t k*conj (g k)*f k := by push_cast; ring
    rw [e1,e2,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum,Complex.re_sum,Finset.mul_sum,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zero_sub,gridCube_neg p]
    have ra := real_of_conj (gridCube_conj p t k)
    have rb : ((((conj (g k)*f k).re:ℝ)):ℂ)=conj (g k)*f k :=
      real_of_conj (by rw [map_mul,Complex.conj_conj,hg,hf])
    set a := (gridCube205 ν t k).re
    set b := (conj (g k)*f k).re
    have l : gridCube205 ν t k*eSym ν t k*conj (g k)*f k=((a*b:ℝ):ℂ)*eSym ν t k := by
      rw [mul_assoc _ (conj (g k)),← rb,← ra]; push_cast; ring
    have r : conj (g k)*(gMul ν t k*f k)=((6*a*b*Real.cos (t*gridFreq ν k):ℝ):ℂ) := by
      unfold gMul
      rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,rb,ra]
      simp only [Complex.ofReal_ofNat]
      ring
    rw [l,r,Complex.re_ofReal_mul,Complex.ofReal_re,eSym_eq]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]
    ring
  have c1 : (72*(-(4:ℂ)⁻¹*(V:ℂ)⁻¹^3*∑ k,∑ k',2*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹*
      (sqSym ν t (k-k')*Real.cos (t*(gridFreq ν k-gridFreq ν k'))-
        sqSym ν t (k+k')*Real.cos (t*(gridFreq ν k+gridFreq ν k'))))*conj (g k)*f k').re:ℝ)=
      (4*(V:ℂ)⁻¹*((V:ℂ)⁻¹*∑ k,conj (g k)*((V:ℂ)⁻¹*∑ k',gKer ν t k k'*f k'))).re := by
    rw [show (72:ℝ)=((72:ℝ):ℂ).re by simp,← Complex.re_ofReal_mul,Complex.ofReal_ofNat]
    congr 1
    simp only [Finset.mul_sum,gKer]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    norm_num
    ring
  rw [m1,c1,← Complex.add_re,mul_add]
