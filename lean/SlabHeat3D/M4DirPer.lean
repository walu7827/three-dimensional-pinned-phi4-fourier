import SlabHeat3D.M4DirReal

/-!
# M4: the interior principal symbol of the realization

directional.tex, "Realization of a directional weight": "its interior principal symbol is `a`". On
the periodic lattice with constant coefficients, the kernels are translation kernels `f(x-y)`
(`perK`), the characters are their eigenvectors with eigenvalue `f̂(k)=∑_df(d)χ_k(-d)`, and the
realization matrix `[[UEU,UÕ],[-ÕU,Ẽ]]` with `U` the bare periodic root is exactly
polarization-diagonal: `A e_{k,s}=(Ω²Ê-isΩÔ)e_{k,s}` (`perReal_eig`). For a real even profile `Ê`
is real and for a real odd profile `-iÔ` is real, so this is `Ω²E+sΩO` of eq:dir-symbol.
-/

namespace SlabHeat3D
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A real matrix acting on a complex vector. -/
def cAct {X : Type*} [Fintype X] (A : Matrix X X ℝ) (w : X → ℂ) (x : X) : ℂ := ∑ y,(A x y:ℂ)*w y

theorem cAct_mul {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (w : X → ℂ) :
    cAct (A*B) w=cAct A (cAct B w) := by
  funext x
  simp only [cAct,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by ring

theorem cAct_add {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (w : X → ℂ) :
    cAct (A+B) w=cAct A w+cAct B w := by
  funext x; simp only [cAct,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,Pi.add_apply]

theorem cAct_smul {X : Type*} [Fintype X] (r : ℝ) (A : Matrix X X ℝ) (w : X → ℂ) :
    cAct (r • A) w=(r:ℂ) • cAct A w := by
  funext x; simp only [cAct,smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,← mul_sum,Pi.smul_apply]

theorem cAct_neg {X : Type*} [Fintype X] (A : Matrix X X ℝ) (w : X → ℂ) : cAct (-A) w=-cAct A w := by
  funext x; simp only [cAct,neg_apply,Complex.ofReal_neg,neg_mul,sum_neg_distrib,Pi.neg_apply]

theorem cAct_eig {X : Type*} [Fintype X] {A : Matrix X X ℝ} {w : X → ℂ} {a : ℂ}
    (h : ∀ x,cAct A w x=a*w x) : cAct A w=a • w := funext fun x => by rw [h]; rfl

theorem cAct_smulv {X : Type*} [Fintype X] (A : Matrix X X ℝ) (c : ℂ) (w : X → ℂ) :
    cAct A (c • w)=c • cAct A w := by
  funext x; simp only [cAct,Pi.smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- The periodic translation kernel `f(x-y)`. -/
def perK (f : I → ℝ) : Matrix I I ℝ := fun x y => f (x-y)

/-- Its eigenvalue on `χ_k`. -/
def perHat (f : I → ℝ) (k : SlabGrid n M) : ℂ := ∑ d,(f d:ℂ)*slabChar k (-d)

theorem perK_char (f : I → ℝ) (k : SlabGrid n M) : cAct (perK f) (slabChar k)=perHat f k • slabChar k := by
  funext x
  simp only [cAct,perK,perHat,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [← (Equiv.subLeft x).sum_comp (fun d => (f d:ℂ)*slabChar k (-d)*slabChar k x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.subLeft_apply]
  rw [mul_assoc,← slab_char_add,show -(x-y)+x=y by abel]

theorem root_char' {ν : ℝ} (hν : 0<ν) (k : SlabGrid n M) :
    cAct (bareRoot ν n M) (slabChar k)=(bareFrequency ν (gridPoint 0 k):ℂ) • slabChar k :=
  funext fun x => root_char hν k x

theorem cAct_fromBlocks (A B C D : Matrix I I ℝ) (u w : I → ℂ) :
    cAct (fromBlocks A B C D) (Sum.elim u w)=Sum.elim (cAct A u+cAct B w) (cAct C u+cAct D w) := by
  funext x
  rcases x with x|x <;> simp [cAct,Fintype.sum_sum_type]

theorem waveSign_sq (s : Bool) : (waveSign s:ℂ)^2=1 := by cases s <;> simp [waveSign]

/-- **The periodic realization is polarization-diagonal with eigenvalue `Ω²Ê-isΩÔ`.** -/
theorem perReal_eig {ν : ℝ} (hν : 0<ν) (fE fO : I → ℝ) (β : SlabGrid n M × Bool) :
    cAct (realMat (bareRoot ν n M) (perK fE) (perK fO)) (pe β)=
      ((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat fE β.1-
        Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat fO β.1) • pe β := by
  have hU := root_char' (n:=n) (M:=M) hν β.1
  have hE := perK_char fE β.1
  have hO := perK_char fO β.1
  have pe_eq : pe β=Sum.elim ((vc n M*energyPolar β.2 false) • slabChar β.1) ((vc n M*energyPolar β.2 true) • slabChar β.1) := by
    funext x; rcases x with x|x <;> simp [pe] <;> ring
  rw [pe_eq,realMat,cAct_fromBlocks]
  simp only [cAct_mul,cAct_add,cAct_smul,cAct_neg,cAct_smulv,hU,hE,hO,smul_smul]
  have r := polar_rel2 β.2
  have w2 := waveSign_sq β.2
  set Ω : ℂ := (bareFrequency ν (gridPoint 0 β.1):ℂ)
  set χ := slabChar (n:=n) (M:=M) β.1
  funext x
  rcases x with x|x <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,
    smul_eq_mul] <;> push_cast
  · linear_combination (Ω*perHat fO β.1*vc n M*χ x*(Complex.I*waveSign β.2))*r+
      (Ω*perHat fO β.1*vc n M*χ x*energyPolar β.2 true*Complex.I^2)*w2+
      (Ω*perHat fO β.1*vc n M*χ x*energyPolar β.2 true)*Complex.I_sq
  · linear_combination (-(Ω*perHat fO β.1*vc n M*χ x))*r

/-- **The symbol of a shifted profile**: `f(·-e)` has symbol `f̂·χ_k(-e)`. -/
theorem perHat_shift (f : I → ℝ) (e : I) (k : SlabGrid n M) :
    perHat (fun d => f (d-e)) k=perHat f k*slabChar k (-e) := by
  simp only [perHat,sum_mul]
  rw [← (Equiv.subRight e).sum_comp (fun d => (f d:ℂ)*slabChar k (-d)*slabChar k (-e))]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_assoc,← slab_char_add]
  simp only [Equiv.subRight_apply]
  congr 2; abel

/-- **The central-difference profile** `f(·-e)-f(·+e)` has symbol `f̂(χ_k(-e)-χ_k(e))`. -/
theorem perHat_central (f : I → ℝ) (e : I) (k : SlabGrid n M) :
    perHat (fun d => f (d-e)-f (d+e)) k=perHat f k*(slabChar k (-e)-slabChar k e) := by
  have h1 := perHat_shift f e k
  have h2 := perHat_shift f (-e) k
  simp only [sub_neg_eq_add,neg_neg] at h2
  have : perHat (fun d => f (d-e)-f (d+e)) k=perHat (fun d => f (d-e)) k-perHat (fun d => f (d+e)) k := by
    simp only [perHat,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [this,h1,h2]; ring

/-- **The polarization `2×2` block of a translation-invariant block matrix.** If the four blocks
have eigenvalues `α,b,c,d` on `χ_k`, then
`⟨e_{k,s'},[[A,B],[C,D]]e_{k,s}⟩=ρ̄'(αρ+bπ)+π̄'(cρ+dπ)`, `ρ,π` the components of `e_s`. -/
theorem blk_entry (A B C D : Matrix I I ℝ) (k : SlabGrid n M) {α b c d : ℂ}
    (hA : cAct A (slabChar k)=α • slabChar k) (hB : cAct B (slabChar k)=b • slabChar k)
    (hC : cAct C (slabChar k)=c • slabChar k) (hD : cAct D (slabChar k)=d • slabChar k) (s s' : Bool) :
    ∑ x,conj (pe (k,s') x)*cAct (fromBlocks A B C D) (pe (k,s)) x=
      conj (energyPolar s' false)*(α*energyPolar s false+b*energyPolar s true)+
        conj (energyPolar s' true)*(c*energyPolar s false+d*energyPolar s true) := by
  have pe_eq : ∀ s : Bool,pe (k,s)=Sum.elim ((vc n M*energyPolar s false) • slabChar k)
      ((vc n M*energyPolar s true) • slabChar k) := fun s => by
    funext x; rcases x with x|x <;> simp [pe] <;> ring
  rw [pe_eq s,cAct_fromBlocks]
  simp only [cAct_smulv,hA,hB,hC,hD,smul_smul]
  have orth := slab_char_orth (n:=n) (M:=M) k k
  rw [if_pos rfl] at orth
  have hv := vc_sq (n:=n) (M:=M)
  have hV : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  rw [Fintype.sum_sum_type]
  simp only [pe,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  have e1 : ∀ (u w : ℂ),∑ x : I,conj (vc n M)*conj (slabChar k x)*u*(w*slabChar k x)=
      conj (vc n M)*u*w*∑ x : I,conj (slabChar k x)*slabChar k x := by
    intro u w; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e2 : ∀ (u w w' : ℂ),∑ x : I,conj (vc n M)*conj (slabChar k x)*u*(w*slabChar k x+w'*slabChar k x)=
      conj (vc n M)*u*(w+w')*∑ x : I,conj (slabChar k x)*slabChar k x := by
    intro u w w'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e2,e2,orth]
  have : conj (vc n M)*((vc n M):ℂ)*(slabVolume n M:ℂ)=1 := by
    rw [hv]; push_cast; exact inv_mul_cancel₀ hV
  linear_combination (conj (energyPolar s' false)*(α*energyPolar s false+b*energyPolar s true)+
    conj (energyPolar s' true)*(c*energyPolar s false+d*energyPolar s true))*this

theorem perK_transpose (f : I → ℝ) : (perK f)ᵀ=perK (fun d => f (-d)) := by
  ext x y; simp [perK,transpose_apply,neg_sub]

theorem perHat_neg (f : I → ℝ) (k : SlabGrid n M) : perHat (fun d => f (-d)) k=conj (perHat f k) := by
  simp only [perHat,map_sum,map_mul,Complex.conj_ofReal,slab_char_conj,neg_neg]
  exact Equiv.sum_comp (Equiv.neg I) (fun d => (f d:ℂ)*slabChar k d)

theorem cAct_zero' (w : I → ℂ) : cAct (0 : Matrix I I ℝ) w=(0:ℂ) • w := by
  funext x; simp [cAct]

theorem polar_vals (s : Bool) : energyPolar s false=1/(Real.sqrt 2:ℂ) ∧
    energyPolar s true=-Complex.I*waveSign s/(Real.sqrt 2:ℂ) := by
  cases s <;> simp [energyPolar,waveSign] <;> ring

theorem sqrt2_sq : (Real.sqrt 2:ℂ)^2=2 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num

/-- **The polarization-diagonal value of the first-order term** `⟨m_1,Dp⟩` (Lean coordinates:
`[[0,UD/2],[DᵀU/2,0]]`) on the periodic lattice: `(isΩ/4)(\overline{D̂}-D̂)=(sΩ/2)Im D̂`. -/
theorem drift_diag {ν : ℝ} (hν : 0<ν) (fD : I → ℝ) (k : SlabGrid n M) (s : Bool) :
    ∑ x,conj (pe (k,s) x)*cAct (fromBlocks 0 ((1/2:ℝ) • (bareRoot ν n M*perK fD))
      ((1/2:ℝ) • ((perK fD)ᵀ*bareRoot ν n M)) 0) (pe (k,s)) x=
      Complex.I*waveSign s*(bareFrequency ν (gridPoint 0 k):ℂ)/4*(conj (perHat fD k)-perHat fD k) := by
  have hU := root_char' (n:=n) (M:=M) hν k
  have hD := perK_char fD k
  have hDt := perK_char (fun d => fD (-d)) k
  rw [perHat_neg] at hDt
  rw [← perK_transpose] at hDt
  have hB : cAct ((1/2:ℝ) • (bareRoot ν n M*perK fD)) (slabChar k)=
      (((1/2:ℝ):ℂ)*((bareFrequency ν (gridPoint 0 k):ℂ)*perHat fD k)) • slabChar k := by
    rw [cAct_smul,cAct_mul,hD,cAct_smulv,hU,smul_smul,smul_smul]; ring_nf
  have hC : cAct ((1/2:ℝ) • ((perK fD)ᵀ*bareRoot ν n M)) (slabChar k)=
      (((1/2:ℝ):ℂ)*(conj (perHat fD k)*(bareFrequency ν (gridPoint 0 k):ℂ))) • slabChar k := by
    rw [cAct_smul,cAct_mul,hU,cAct_smulv,hDt,smul_smul,smul_smul]; ring_nf
  rw [blk_entry _ _ _ _ k (cAct_zero' _) hB hC (cAct_zero' _) s s]
  obtain ⟨p1,p2⟩ := polar_vals s
  rw [p1,p2]
  have r2 := sqrt2_sq
  have h2 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  simp only [map_div₀,map_one,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  field_simp
  linear_combination (-2*((bareFrequency ν (gridPoint 0 k):ℂ)*Complex.I*waveSign s*
    (conj (perHat fD k)-perHat fD k)))*r2

/-- **The polarization-diagonal value of the odd first-order term** `-⟨p,Dp⟩` (block
`-(D+Dᵀ)/2` on momenta): `-(D̂+\overline{D̂})/4`. -/
theorem driftO_diag (fD : I → ℝ) (k : SlabGrid n M) (s : Bool) :
    ∑ x,conj (pe (k,s) x)*cAct (fromBlocks 0 0 0 (-((1/2:ℝ) • (perK fD+(perK fD)ᵀ)))) (pe (k,s)) x=
      -(perHat fD k+conj (perHat fD k))/4 := by
  have hD := perK_char fD k
  have hDt := perK_char (fun d => fD (-d)) k
  rw [perHat_neg,← perK_transpose] at hDt
  have hB : cAct (-((1/2:ℝ) • (perK fD+(perK fD)ᵀ))) (slabChar k)=
      (-(((1/2:ℝ):ℂ)*(perHat fD k+conj (perHat fD k)))) • slabChar k := by
    rw [cAct_neg,cAct_smul,cAct_add,hD,hDt,← add_smul,smul_smul,neg_smul]
  rw [blk_entry _ _ _ _ k (cAct_zero' _) (cAct_zero' _) (cAct_zero' _) hB s s]
  obtain ⟨p1,p2⟩ := polar_vals s
  rw [p1,p2]
  have r2 := sqrt2_sq
  have w2 := waveSign_sq s
  have h2 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  simp only [map_div₀,map_one,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  field_simp
  linear_combination (4*(perHat fD k+conj (perHat fD k))*(waveSign s:ℂ)^2)*Complex.I_sq+
    (-4*(perHat fD k+conj (perHat fD k)))*w2+(2*(perHat fD k+conj (perHat fD k)))*r2

theorem perK_comm (f g : I → ℝ) : perK f*perK g=perK g*perK f := by
  ext x y
  simp only [Matrix.mul_apply,perK]
  rw [← (Equiv.subLeft (x+y)).sum_comp (fun u => g (x-u)*f (u-y))]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.subLeft_apply]
  rw [mul_comm]; congr 2 <;> abel

/-- The centred representative of a normal difference. -/
def crep (d : Fin (n+1)) : ℤ := if 2*d.val ≤ n then d.val else (d.val:ℤ)-(n+1)

/-- The periodic wrap of a profile. -/
def wrapP (f : ℤ → Face M → ℝ) : I → ℝ := fun d => f (crep d.1) d.2

theorem fin_sub_val (a b : Fin (n+1)) :
    (((a-b : Fin (n+1)).val:ℕ):ℤ)=if b.val ≤ a.val then (a.val:ℤ)-b.val else (a.val:ℤ)-b.val+(n+1) := by
  rw [Fin.sub_def]
  simp only
  split_ifs with h
  · rw [show n+1-b.val+a.val=(a.val-b.val)+(n+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    push_cast [h]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; push_cast [show b.val ≤ n+1 by omega]; ring

theorem crep_sub {a b : Fin (n+1)} {R : ℕ} (hR : 2*R<n+1) (h : (a:ℤ)-b ≤ R ∧ (b:ℤ)-a ≤ R) :
    crep (a-b)=(a:ℤ)-b := by
  have hv := fin_sub_val a b
  unfold crep
  split_ifs at hv ⊢ with h1 h2 h2 <;> omega

/-- **Away from the wrap the constant-coefficient midpoint kernel is the periodic one.** -/
theorem mid_eq_per {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*R<n+1) (l l' : Site n M)
    (h : ((l.1:ℕ):ℤ)-(l'.1:ℕ)<n+1-R ∧ ((l'.1:ℕ):ℤ)-(l.1:ℕ)<n+1-R) :
    midK n (fun _ => 1) f l l'=perK (wrapP f) l l' := by
  simp only [midK,perK,wrapP,one_mul,Prod.fst_sub,Prod.snd_sub]
  by_cases hc : ((l.1:ℕ):ℤ)-(l'.1:ℕ) ≤ R ∧ ((l'.1:ℕ):ℤ)-(l.1:ℕ) ≤ R
  · rw [crep_sub hR hc]
  · have h1 : (R:ℤ)<(|((l.1:ℕ):ℤ)-((l'.1:ℕ):ℤ)|) := by
      rcases not_and_or.mp hc with h|h
      · exact lt_abs.mpr (Or.inl (by omega))
      · exact lt_abs.mpr (Or.inr (by omega))
    rw [hf _ _ h1]
    symm; apply hf
    have hv := fin_sub_val l.1 l'.1
    unfold crep
    split_ifs at hv ⊢ with h2 h3 h3
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega

/-- **A matrix diagonal in the characters is a periodic translation kernel.** -/
theorem perK_of_char (A : Matrix I I ℝ) (ev : SlabGrid n M → ℂ)
    (hA : ∀ k,cAct A (slabChar k)=ev k • slabChar k) : A=perK (fun d => A d 0) := by
  have hV : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have rep : ∀ x y : I,(A x y:ℂ)*(slabVolume n M:ℂ)=∑ k,ev k*slabChar k (x-y) := by
    intro x y
    have e1 : (A x y:ℂ)*(slabVolume n M:ℂ)=∑ z,(A x z:ℂ)*∑ k,slabChar k (z-y) := by
      have : ∀ z,(A x z:ℂ)*∑ k,slabChar k (z-y)=if z=y then (A x y:ℂ)*(slabVolume n M:ℂ) else 0 := by
        intro z
        rw [slab_char_sum]
        by_cases h : z=y
        · subst h; simp
        · rw [if_neg (sub_ne_zero.mpr h),if_neg h,mul_zero]
      rw [sum_congr rfl fun z _ => this z,sum_ite_eq']; simp
    rw [e1]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h := congrFun (hA k) x
    simp only [cAct,Pi.smul_apply,smul_eq_mul] at h
    have : ∀ z,(A x z:ℂ)*slabChar k (z-y)=(A x z:ℂ)*slabChar k z*slabChar k (-y) := by
      intro z; rw [mul_assoc,← slab_char_add,sub_eq_add_neg]
    rw [sum_congr rfl fun z _ => this z,← sum_mul,h,mul_assoc,← slab_char_add,sub_eq_add_neg]
  ext x y
  simp only [perK]
  have h1 := rep x y
  have h2 := rep (x-y) 0
  rw [sub_zero] at h2
  have : (A x y:ℂ)=(A (x-y) 0:ℂ) := by
    have := h1.trans h2.symm
    exact mul_right_cancel₀ hV this
  exact_mod_cast this

/-- **The commutator of a periodic kernel with a constant midpoint kernel vanishes between layers
at depth at least `R`.** -/
theorem per_mid_comm_deep {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*R<n+1) (w : I → ℝ)
    (l l' : Site n M) (hl : R ≤ l.1.val ∧ l.1.val+R ≤ n) (hl' : R ≤ l'.1.val ∧ l'.1.val+R ≤ n) :
    (perK w*midK n (fun _ => 1) f-midK n (fun _ => 1) f*perK w) l l'=0 := by
  have e1 : (perK w*midK n (fun _ => 1) f) l l'=(perK w*perK (wrapP f) : Matrix I I ℝ) l l' := by
    simp only [Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [mid_eq_per hf hR u l' (by omega)]
  have e2 : (midK n (fun _ => 1) f*perK w) l l'=(perK (wrapP f)*perK w : Matrix I I ℝ) l l' := by
    simp only [Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [mid_eq_per hf hR l u (by omega)]
  rw [sub_apply,e1,e2,perK_comm,sub_self]

/-- **Commutator of a periodic kernel with a midpoint kernel between deep layers**: at most
`L/(2n)·∑_u(...)` for an `L`-Lipschitz coefficient. -/
theorem per_mid_comm_bound {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*R<n+1) (w : I → ℝ)
    {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hc : ∀ x y,|c x-c y| ≤ L*|x-y|)
    (l l' : Site n M) (hl : R ≤ l.1.val ∧ l.1.val+R ≤ n) (hl' : R ≤ l'.1.val ∧ l'.1.val+R ≤ n) :
    |(perK w*midK n c f-midK n c f*perK w) l l'| ≤
      L/(2*n)*∑ u,((abs (perK w l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))+
        (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (perK w u l'))) := by
  have h := mid_freeze (perK w) hL hc f l l'
  rw [per_mid_comm_deep hf hR w l l' hl hl',mul_zero,sub_zero] at h
  exact h

end
end SlabHeat3D
