import SlabHeat3D.M4DirLeg
import SlabHeat3D.M4SymbolFourier

/-!
# M4: the kernels of a symbol's wave-number factors (plane waves as point kernels)

directional.tex, "Realization of a directional weight": the wave-number factors of a symbol are
finite sums of plane waves `e^{ih·k}`, whose coefficients give the (midpoint) kernels. Here a plane
wave is the point kernel `ptK h`, whose periodic symbol is exactly `e^{ih·k}` at the grid wave
numbers once the normal shift fits the slab (`perHat_ptK`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped ComplexConjugate
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The point kernel at the shift `h`. -/
def ptK (h : ℤ × ℤ × ℤ) : ℤ → Face M → ℝ :=
  fun d y => if d=h.1 ∧ y=((h.2.1:ZMod M),(h.2.2:ZMod M)) then 1 else 0

omit [NeZero M] in
theorem crep_cast (d : Fin (n+1)) : ((crep d:ℤ):ZMod (n+1))=ZMod.finEquiv (n+1) d := by
  have hv : (ZMod.finEquiv (n+1) d).val=d.val := rfl
  unfold crep
  split_ifs
  · rw [Int.cast_natCast,← hv,ZMod.natCast_zmod_val]
  · rw [Int.cast_sub,Int.cast_natCast,← hv,ZMod.natCast_zmod_val]
    have : ((((n:ℤ)+1:ℤ)):ZMod (n+1))=0 := by exact_mod_cast ZMod.natCast_self (n+1)
    rw [this,sub_zero]

omit [NeZero M] in
theorem crep_bounds (d : Fin (n+1)) : -(n+1:ℤ) ≤ 2*crep d ∧ 2*crep d ≤ n := by
  have := d.isLt
  unfold crep; split_ifs <;> omega

omit [NeZero M] in
/-- The representative is determined by its class, for shifts that fit the slab. -/
theorem crep_eq_iff (d : Fin (n+1)) {h : ℤ} (hh : 2*|h| ≤ n) :
    crep d=h ↔ ((h:ℤ):ZMod (n+1))=ZMod.finEquiv (n+1) d := by
  constructor
  · rintro rfl; exact crep_cast d
  · intro e
    rw [← crep_cast,ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c,hc⟩ := e
    have hb := crep_bounds d
    have h1 : 2*h ≤ n := by linarith [le_abs_self h]
    have h2 : -(n:ℤ) ≤ 2*h := by linarith [neg_abs_le h]
    rcases lt_trichotomy c 0 with hc0|hc0|hc0
    · have : ((n+1:ℕ):ℤ)*c ≤ -((n+1:ℕ):ℤ) := by nlinarith
      push_cast at this hc; omega
    · subst hc0; omega
    · have : ((n+1:ℕ):ℤ) ≤ ((n+1:ℕ):ℤ)*c := by nlinarith
      push_cast at this hc; omega

/-- **The symbol of a point kernel** is the plane wave at the grid wave number. -/
theorem perHat_ptK (h : ℤ × ℤ × ℤ) (hh : 2*|h.1| ≤ n) (k : SlabGrid n M) :
    perHat (wrapP (ptK (M:=M) h)) k=pw h (gwv k) := by
  set d0 : I := ((ZMod.finEquiv (n+1)).symm (h.1:ZMod (n+1)),((h.2.1:ZMod M),(h.2.2:ZMod M)))
  have hd0 : crep d0.1=h.1 := (crep_eq_iff _ hh).mpr (by simp [d0])
  unfold perHat
  rw [sum_eq_single d0]
  · simp only [wrapP,ptK,hd0]
    simp only [slabChar,faceCharacter,Prod.fst_neg,Prod.snd_neg,map_neg,mul_neg,neg_neg,d0,
      RingEquiv.apply_symm_apply,neg_add]
    rw [AddChar.map_add_eq_mul,grid_character,grid_character,grid_character]
    simp only [pw,gwv,if_true,and_self,Complex.ofReal_one,one_mul]; ring
  · intro d _ hd
    simp only [wrapP,ptK]
    rw [if_neg,Complex.ofReal_zero,zero_mul]
    rintro ⟨e1,e2⟩
    apply hd
    have := (crep_eq_iff d.1 hh).mp e1
    ext1
    · simp only [d0]; rw [this]; simp
    · exact e2
  · intro h0; exact absurd (mem_univ _) h0

theorem pw_neg_k (h : ℤ × ℤ × ℤ) (k : SlabWave) : pw h (-k)=conj (pw h k) := by
  simp only [pw,Prod.fst_neg,Prod.snd_neg,map_mul]
  rw [← fourier_neg,← fourier_neg,← fourier_neg]
  simp only [fourier_apply,neg_smul,smul_neg]

theorem pw_neg_h (h : ℤ × ℤ × ℤ) (k : SlabWave) : pw (-h) k=conj (pw h k) := by
  simp only [pw,Prod.fst_neg,Prod.snd_neg,map_mul,fourier_neg]

theorem perHat_fsum {ι : Type*} (F : Finset ι) (a : ι → ℝ) (g : ι → I → ℝ) (k : SlabGrid n M) :
    perHat (fun d => ∑ i ∈ F,a i*g i d) k=∑ i ∈ F,(a i:ℂ)*perHat (g i) k := by
  simp only [perHat,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem perHat_add' (g g' : I → ℝ) (k : SlabGrid n M) :
    perHat (fun d => g d+g' d) k=perHat g k+perHat g' k := by
  simp only [perHat,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem perHat_sub' (g g' : I → ℝ) (k : SlabGrid n M) :
    perHat (fun d => g d-g' d) k=perHat g k-perHat g' k := by
  simp only [perHat,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

/-- The even kernel of a plane-wave expansion. -/
def evenK {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) : ℤ → Face M → ℝ :=
  fun d y => ∑ i ∈ F,(c i).re/2*(ptK (h i) d y+ptK (-h i) d y)

/-- The odd kernel of a plane-wave expansion. -/
def oddK {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) : ℤ → Face M → ℝ :=
  fun d y => ∑ i ∈ F,(c i).im/2*(ptK (h i) d y-ptK (-h i) d y)

/-- The normal range of a plane-wave expansion. -/
def pwR {ι : Type*} (F : Finset ι) (h : ι → ℤ × ℤ × ℤ) : ℕ := F.sup fun i => (h i).1.natAbs

theorem pwR_le {ι : Type*} {F : Finset ι} {h : ι → ℤ × ℤ × ℤ} {i : ι} (hi : i ∈ F) :
    |(h i).1| ≤ (pwR F h:ℤ) := by
  have := Finset.le_sup (f := fun i => (h i).1.natAbs) hi
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem ptK_range {h : ℤ × ℤ × ℤ} {R : ℕ} (hh : |h.1| ≤ R) : NRange R (ptK (M:=M) h) := by
  intro d y hd
  simp only [ptK]; rw [if_neg]; rintro ⟨rfl,_⟩; exact absurd hh (not_le.mpr hd)

theorem ptK_neg (h : ℤ × ℤ × ℤ) (d : ℤ) (y : Face M) : ptK (-h) (-d) (-y)=ptK h d y := by
  simp only [ptK,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_inj]
  congr 1; apply propext; constructor
  · rintro ⟨a,b⟩; exact ⟨a,by rw [← neg_neg y,b]; simp⟩
  · rintro ⟨a,b⟩; exact ⟨a,by rw [b]; simp⟩

theorem evenK_range {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) :
    NRange (pwR F h) (evenK (M:=M) F c h) := by
  intro d y hd
  refine sum_eq_zero fun i hi => ?_
  have e := pwR_le (h:=h) hi
  rw [ptK_range e d y hd,ptK_range (by simpa using e) d y hd]; ring

theorem oddK_range {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) :
    NRange (pwR F h) (oddK (M:=M) F c h) := by
  intro d y hd
  refine sum_eq_zero fun i hi => ?_
  have e := pwR_le (h:=h) hi
  rw [ptK_range e d y hd,ptK_range (by simpa using e) d y hd]; ring

theorem evenK_sym {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) (d : ℤ) (y : Face M) :
    evenK F c h (-d) (-y)=evenK F c h d y := by
  simp only [evenK]
  refine sum_congr rfl fun i _ => ?_
  have a : ptK (h i) (-d) (-y)=ptK (-h i) d y := by rw [← ptK_neg (-h i) d y,neg_neg]
  have b : ptK (-h i) (-d) (-y)=ptK (h i) d y := ptK_neg (h i) d y
  rw [a,b]; ring

theorem oddK_sym {ι : Type*} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) (d : ℤ) (y : Face M) :
    oddK F c h (-d) (-y)=-oddK F c h d y := by
  simp only [oddK,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a : ptK (h i) (-d) (-y)=ptK (-h i) d y := by rw [← ptK_neg (-h i) d y,neg_neg]
  have b : ptK (-h i) (-d) (-y)=ptK (h i) d y := ptK_neg (h i) d y
  rw [a,b]; ring

/-- **The even wave-number factor is the symbol of its even kernel**: if `T` is real, even, with
plane-wave expansion `∑c_ie^{ih_i·k}`, then `\hat f=T` at the grid wave numbers once `2R≤n`. -/
theorem perHat_evenK {ι : Type*} {F : Finset ι} {c : ι → ℂ} {h : ι → ℤ × ℤ × ℤ} {T : SlabWave → ℝ}
    (e : ∀ k,(T k:ℂ)=∑ i ∈ F,c i*pw (h i) k) (hT : ∀ k,T (-k)=T k) (hn : 2*pwR F h ≤ n)
    (k : SlabGrid n M) : perHat (wrapP (evenK F c h)) k=T (gwv k) := by
  have hp : ∀ i ∈ F,2*|(h i).1| ≤ n := fun i hi => by have := pwR_le (h:=h) hi; omega
  have hp' : ∀ i ∈ F,2*|(-h i).1| ≤ n := fun i hi => by simpa using hp i hi
  have : wrapP (n:=n) (evenK (M:=M) F c h)=fun d => ∑ i ∈ F,(c i).re/2*(wrapP (ptK (h i)) d+wrapP (ptK (-h i)) d) := rfl
  rw [this,perHat_fsum]
  rw [sum_congr rfl fun i hi => by rw [perHat_add',perHat_ptK _ (hp i hi),perHat_ptK _ (hp' i hi),pw_neg_h]]
  -- `T=(T(k)+T(-k))/2`
  set w := gwv k
  have e1 := e w
  have e2 := e (-w)
  rw [hT] at e2
  simp only [pw_neg_k] at e2
  apply Complex.ext
  · have r1 := congrArg Complex.re e1
    have r2 := congrArg Complex.re e2
    simp only [Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im] at r1 r2 ⊢
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.conj_re,
      Complex.conj_im,zero_mul,sub_zero] at ⊢
    have : T w=(∑ i ∈ F,((c i).re*(pw (h i) w).re-(c i).im*(pw (h i) w).im)+
        ∑ i ∈ F,((c i).re*(pw (h i) w).re-(c i).im*(-(pw (h i) w).im)))/2 := by linarith
    rw [this,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun i _ => by ring
  · simp only [Complex.ofReal_im,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,zero_mul,add_zero]
    exact sum_eq_zero fun i _ => by ring

/-- **The odd wave-number factor**: `\hat f=-iT` for the odd kernel of a real odd `T`. -/
theorem perHat_oddK {ι : Type*} {F : Finset ι} {c : ι → ℂ} {h : ι → ℤ × ℤ × ℤ} {T : SlabWave → ℝ}
    (e : ∀ k,(T k:ℂ)=∑ i ∈ F,c i*pw (h i) k) (hT : ∀ k,T (-k)=-T k) (hn : 2*pwR F h ≤ n)
    (k : SlabGrid n M) : perHat (wrapP (oddK F c h)) k=-Complex.I*T (gwv k) := by
  have hp : ∀ i ∈ F,2*|(h i).1| ≤ n := fun i hi => by have := pwR_le (h:=h) hi; omega
  have hp' : ∀ i ∈ F,2*|(-h i).1| ≤ n := fun i hi => by simpa using hp i hi
  have : wrapP (n:=n) (oddK (M:=M) F c h)=fun d => ∑ i ∈ F,(c i).im/2*(wrapP (ptK (h i)) d-wrapP (ptK (-h i)) d) := rfl
  rw [this,perHat_fsum]
  rw [sum_congr rfl fun i hi => by rw [perHat_sub',perHat_ptK _ (hp i hi),perHat_ptK _ (hp' i hi),pw_neg_h]]
  set w := gwv k
  have e1 := e w
  have e2 := e (-w)
  rw [hT] at e2
  simp only [pw_neg_k] at e2
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    simp only [zero_mul,sub_zero,neg_zero,sub_self,mul_zero,zero_sub]
    exact sum_eq_zero fun i _ => by ring
  · have r1 := congrArg Complex.re e1
    have r2 := congrArg Complex.re e2
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im] at r1 r2
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    simp only [zero_mul,add_zero,mul_zero,neg_zero,zero_add,neg_mul,one_mul,mul_neg]
    have : T w=(∑ i ∈ F,((c i).re*(pw (h i) w).re-(c i).im*(pw (h i) w).im)-
        ∑ i ∈ F,((c i).re*(pw (h i) w).re-(c i).im*(-(pw (h i) w).im)))/2 := by linarith
    rw [this,← sum_sub_distrib,sum_div,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring

theorem sum_ind_le_one {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P]
    (hP : ∀ u u',P u → P u' → u=u') : ∑ u,(if P u then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have : (univ.filter P).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hP a b (by simpa using ha) (by simpa using hb)
  exact_mod_cast this

theorem ptK_abs (h : ℤ × ℤ × ℤ) (d : ℤ) (y : Face M) : (abs (ptK h d y))=ptK h d y := by
  unfold ptK; split_ifs <;> simp

/-- The four `ℓ¹` sums of a point kernel are at most `1`. -/
theorem ptK_l1 (h : ℤ × ℤ × ℤ) (v : I) :
    (∑ u : I,(abs (ptK h ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ 1) ∧
    (∑ u : I,(abs (ptK h ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ 1) ∧
    (∑ u : I,(abs (wrapP (ptK h) (v-u))) ≤ 1) ∧ (∑ u : I,(abs (wrapP (ptK h) (u-v))) ≤ 1) := by
  simp only [wrapP,ptK_abs]
  simp only [ptK]
  refine ⟨sum_ind_le_one _ ?_,sum_ind_le_one _ ?_,sum_ind_le_one _ ?_,sum_ind_le_one _ ?_⟩
  · rintro u u' ⟨a,b⟩ ⟨a',b'⟩
    ext1
    · apply Fin.ext; omega
    · rw [← b'] at b; exact (sub_right_inj.mp b)
  · rintro u u' ⟨a,b⟩ ⟨a',b'⟩
    ext1
    · apply Fin.ext; omega
    · rw [← b'] at b; exact (sub_left_inj.mp b)
  · rintro u u' ⟨a,b⟩ ⟨a',b'⟩
    have c := crep_cast (v-u).1
    have c' := crep_cast (v-u').1
    rw [a] at c; rw [a',c] at c'
    have e1 : (v-u).1=(v-u').1 := (ZMod.finEquiv (n+1)).injective c'
    ext1
    · exact sub_right_inj.mp e1
    · rw [← b'] at b; exact sub_right_inj.mp b
  · rintro u u' ⟨a,b⟩ ⟨a',b'⟩
    have c := crep_cast (u-v).1
    have c' := crep_cast (u'-v).1
    rw [a] at c; rw [a',c] at c'
    have e1 : (u-v).1=(u'-v).1 := (ZMod.finEquiv (n+1)).injective c'
    ext1
    · exact sub_left_inj.mp e1
    · rw [← b'] at b; exact sub_left_inj.mp b

/-- **A finite combination of point kernels**, of total mass `A` and normal range `R`. -/
def PtSum (A : ℝ) (R : ℕ) (f : ℤ → Face M → ℝ) : Prop :=
  ∃ (ι : Type) (F : Finset ι) (a : ι → ℝ) (h : ι → ℤ × ℤ × ℤ),(∀ d y,f d y=∑ i ∈ F,a i*ptK (h i) d y) ∧
    ∑ i ∈ F,|a i| ≤ A ∧ ∀ i ∈ F,|(h i).1| ≤ R

theorem ptsum_range {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) : NRange R f := by
  obtain ⟨ι,F,a,h,e,-,hr⟩ := hf
  intro d y hd
  rw [e]; exact sum_eq_zero fun i hi => by rw [ptK_range (hr i hi) d y hd,mul_zero]

theorem l1_comb {X ι : Type*} [Fintype X] (F : Finset ι) (a : ι → ℝ) (g : ι → X → ℝ)
    (hg : ∀ i ∈ F,∑ u,(abs (g i u)) ≤ 1) : ∑ u,(abs (∑ i ∈ F,a i*g i u)) ≤ ∑ i ∈ F,(abs (a i)) := by
  calc ∑ u,(abs (∑ i ∈ F,a i*g i u)) ≤ ∑ u,∑ i ∈ F,(abs (a i))*(abs (g i u)) :=
        sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
    _=∑ i ∈ F,(abs (a i))*∑ u,(abs (g i u)) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i ∈ F,(abs (a i))*1 := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)
    _=_ := by simp

/-- **The `ℓ¹` sums of a point combination** (the hypotheses of `GoodMid` and `GoodWrap`). -/
theorem ptsum_l1 {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) (v : I) :
    (∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ A) ∧
    (∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ A) ∧
    (∑ u : I,(abs (wrapP f (v-u))) ≤ A) ∧ (∑ u : I,(abs (wrapP f (u-v))) ≤ A) := by
  obtain ⟨ι,F,a,h,e,hA,-⟩ := hf
  simp only [wrapP,e]
  exact ⟨(l1_comb F a _ fun i _ => (ptK_l1 (h i) v).1).trans hA,
    (l1_comb F a _ fun i _ => (ptK_l1 (h i) v).2.1).trans hA,
    (l1_comb F a (fun i u => wrapP (ptK (h i)) (v-u)) fun i _ => (ptK_l1 (h i) v).2.2.1).trans hA,
    (l1_comb F a (fun i u => wrapP (ptK (h i)) (u-v)) fun i _ => (ptK_l1 (h i) v).2.2.2).trans hA⟩

theorem ptK_shift (h : ℤ × ℤ × ℤ) (e d : ℤ) (y : Face M) : ptK h (d-e) y=ptK (h.1+e,h.2) d y := by
  simp only [ptK]; congr 1; apply propext; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b⟩

/-- The normal difference of a point combination is one, of twice the mass and range `R+1`. -/
theorem ptsum_ndiff {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) : PtSum (2*A) (R+1) (ndiff f) := by
  obtain ⟨ι,F,a,h,e,hA,hr⟩ := hf
  refine ⟨ι ⊕ ι,F.disjSum F,Sum.elim a (fun i => -a i),Sum.elim (fun i => ((h i).1+1,(h i).2))
    (fun i => ((h i).1-1,(h i).2)),fun d y => ?_,?_,?_⟩
  · rw [sum_disjSum]; simp only [ndiff,e,Sum.elim_inl,Sum.elim_inr,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ptK_shift,show d+1=d-(-1) by ring,ptK_shift]; simp only [sub_eq_add_neg]; ring
  · rw [sum_disjSum]; simp only [Sum.elim_inl,Sum.elim_inr,abs_neg]; linarith
  · intro i hi
    rcases i with i|i <;> simp only [mem_disjSum,Sum.elim_inl,Sum.elim_inr] at hi ⊢
    · have := hr i (by simpa using hi)
      rw [abs_le] at this ⊢; push_cast; constructor <;> linarith
    · have := hr i (by simpa using hi)
      rw [abs_le] at this ⊢; push_cast; constructor <;> linarith

theorem evenK_ptsum {ι : Type} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) :
    PtSum (∑ i ∈ F,‖c i‖) (pwR F h) (evenK (M:=M) F c h) := by
  refine ⟨ι ⊕ ι,F.disjSum F,Sum.elim (fun i => (c i).re/2) (fun i => (c i).re/2),Sum.elim h (fun i => -h i),
    fun d y => ?_,?_,?_⟩
  · rw [sum_disjSum]; simp only [evenK,Sum.elim_inl,Sum.elim_inr,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · rw [sum_disjSum]; simp only [Sum.elim_inl,Sum.elim_inr,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := Complex.abs_re_le_norm (c i)
    rw [abs_div,abs_two]; linarith
  · intro i hi
    rcases i with i|i <;> simp only [mem_disjSum,Sum.elim_inl,Sum.elim_inr] at hi ⊢
    · exact pwR_le (by simpa using hi)
    · simpa using pwR_le (h:=h) (by simpa using hi)

theorem oddK_ptsum {ι : Type} (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ) :
    PtSum (∑ i ∈ F,‖c i‖) (pwR F h) (oddK (M:=M) F c h) := by
  refine ⟨ι ⊕ ι,F.disjSum F,Sum.elim (fun i => (c i).im/2) (fun i => -((c i).im/2)),Sum.elim h (fun i => -h i),
    fun d y => ?_,?_,?_⟩
  · rw [sum_disjSum]; simp only [oddK,Sum.elim_inl,Sum.elim_inr,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · rw [sum_disjSum]; simp only [Sum.elim_inl,Sum.elim_inr,abs_neg,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := Complex.abs_im_le_norm (c i)
    rw [abs_div,abs_two]; linarith
  · intro i hi
    rcases i with i|i <;> simp only [mem_disjSum,Sum.elim_inl,Sum.elim_inr] at hi ⊢
    · exact pwR_le (by simpa using hi)
    · simpa using pwR_le (h:=h) (by simpa using hi)

end
end SlabHeat3D
