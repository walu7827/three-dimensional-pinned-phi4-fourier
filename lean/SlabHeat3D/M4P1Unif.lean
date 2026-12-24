import SlabHeat3D.M4DirMainSym

/-!
# M4, (P1) with constants uniform in the position factors

`p1_trig`, `p1_leg`, `p1_ten` with the position factors bounded by `B` and Lipschitz with constant
`L_g` on `[0,1]`: the constants `R,N,C` depend on the wave-number factors, `ζ`, `B` and `L_g` only, so
they are the same for every member of such a family (`p1_ten_U`). The proofs are those of `p1_trig`,
`p1_leg`, `p1_ten`; only the uniform continuity of the position factors is replaced by the Lipschitz
bound. Used for the position factors of eq:dir-S at remaining time `t`, which are uniformly Lipschitz
in `t∈[0,T_0]`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Fin.CommRing

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **(P1) on one leg, trigonometric factors, uniform in the position factors.** -/
theorem p1_trig_U {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → Bool → ℂ) (h : ι → κ → ℤ × ℤ × ℤ)
    {ζ : ℝ} (hζ : 0<ζ) {B Lg : ℝ} (hB' : 0 ≤ B) (hLg : 0 ≤ Lg) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ g : ι → ℝ → ℝ,(∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,|g i u| ≤ B) →
    (∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,∀ v ∈ Set.Icc (0:ℝ) 1,|g i u-g i v| ≤ Lg*|u-v|) →
    (∀ u ∈ Set.Icc (0:ℝ) 1,∀ (s : Bool) (k : SlabWave),0 ≤ ∑ i,g i u*(∑ j,c i j s*pw (h i j) k).re) →
    ∀ n ≥ N,∀ M (_ : NeZero M) (y : SlabCoord (Site n M) → ℝ),
      -ζ*∑ x,y x^2-C*∑ x,(if faceDepth (jSite x)<R then y x^2 else 0) ≤ bil (quantSym g c h) y y := by
  set Si := fun i => ∑ j,∑ s,‖c i j s‖
  set S := ∑ i,Si i
  have hSi : ∀ i,0 ≤ Si i := fun i => sum_nonneg fun j _ => sum_nonneg fun s _ => norm_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun i _ => hSi i
  set ε' := ζ/(2*(S+1))
  have hε' : 0<ε' := by positivity
  have hSε : S*ε' ≤ ζ/2 := by
    simp only [ε']; rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set δ := ε'/(Lg+1)
  have hδ : 0<δ := by positivity
  set R := ∑ i,∑ j,(h i j).1.natAbs
  have hRh : ∀ i j,|(h i j).1| ≤ (R:ℤ) := fun i j => by
    rw [Int.abs_eq_natAbs]
    have : (h i j).1.natAbs ≤ R :=
      (single_le_sum (f:=fun j => (h i j).1.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (single_le_sum (f:=fun i => ∑ j,(h i j).1.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact_mod_cast this
  set K := ∑ i,B*Si i
  have hK : 0 ≤ K := sum_nonneg fun i _ => mul_nonneg hB' (hSi i)
  set L : ℕ := ⌈8*Real.pi^2*R^2*K/ζ⌉₊+1
  have hL : 1 ≤ L := by simp [L]
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hLK : K*(4*Real.pi^2*R^2/L^2) ≤ ζ/2 := by
    have l1 : 8*Real.pi^2*R^2*K/ζ ≤ L := by
      simp only [L]; push_cast; linarith [Nat.le_ceil (8*Real.pi^2*R^2*K/ζ)]
    rw [div_le_iff₀ hζ] at l1
    have p : 0 ≤ K*(4*Real.pi^2*R^2) := by positivity
    rw [show K*(4*Real.pi^2*R^2/L^2)=K*(4*Real.pi^2*R^2)/L^2 by ring,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨R,max (2*R) (⌈(L:ℝ)/δ⌉₊+1),4*K,by positivity,fun g hB hLip hpos n hn M _ y => ?_⟩
  have hn1 : 2*R ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈(L:ℝ)/δ⌉₊+1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ)<n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  have hLn : (L:ℝ)/n<δ := by
    have : (L:ℝ)/δ<n := by
      have := Nat.le_ceil ((L:ℝ)/δ)
      have k : ((⌈(L:ℝ)/δ⌉₊+1 : ℕ):ℝ) ≤ n := by exact_mod_cast hn2
      push_cast at k; linarith
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at this; linarith
  have lay01 : ∀ x : SlabCoord (Site n M),((lay x:ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := fun x =>
    ⟨by positivity,by rw [div_le_one hnpos]; exact_mod_cast lay_le x⟩
  -- localization
  rw [ims _ (fun b x => chiB (n:=n) (M:=M) L b x) (chiB_sum hL) y]
  have E := err_bound (n:=n) (M:=M) g c h hL (R:=R) (by omega) hRh (G:=fun _ => B) (fun i x => hB i _ (lay01 x)) y
  have Ee : ∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*((1/2)*∑ b,(chiB L b x-chiB L b z)^2)=
      ∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z := rfl
  rw [Ee]
  -- frozen blocks
  have blk : ∀ b : Fin (n+2),-S*ε'*∑ x,(chiB (n:=n) (M:=M) L b x*y x)^2 ≤
      bil (quantSym g c h) (fun x => chiB L b x*y x) (fun x => chiB L b x*y x) := by
    intro b
    set xb := clamp01 ((b.val:ℝ)*L/n)
    have xb01 : xb ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
    have := block_bound (n:=n) (M:=M) g c h (xb:=xb) (hpos xb xb01) (S:=Si)
      (fun i β => trigSym_norm (c i) (h i) β) hε'.le (fun x => chiB L b x*y x) (fun i x => ?_)
    · exact this
    by_cases h0 : chiB (n:=n) (M:=M) L b x=0
    · simp [h0]
    obtain ⟨s1,s2⟩ := pouChi_supp h0
    have hd : dist ((lay x:ℝ)/n) xb<δ := by
      rw [Real.dist_eq]
      have e : (lay x:ℝ)/n=clamp01 ((lay x:ℝ)/n) := (clamp01_of_mem (lay01 x).1 (lay01 x).2).symm
      rw [e]
      refine (clamp01_lip _ _).trans_lt ?_
      rw [show (lay x:ℝ)/n-(b.val:ℝ)*L/n=((lay x:ℝ)/L-b.val)*(L/n) by field_simp,abs_mul,
        abs_of_pos (by positivity : (0:ℝ)<L/n)]
      have : |(lay x:ℝ)/L-b.val|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      calc (abs ((lay x:ℝ)/L-b.val))*(L/n)<1*(L/n) := mul_lt_mul_of_pos_right this (by positivity)
        _=L/n := one_mul _
        _<δ := hLn
    have hg' : |g i ((lay x:ℝ)/n)-g i xb| ≤ ε' := by
      rw [Real.dist_eq] at hd
      refine (hLip i _ (lay01 x) _ xb01).trans ?_
      have : Lg*|(lay x:ℝ)/n-xb| ≤ Lg*δ := mul_le_mul_of_nonneg_left hd.le hLg
      refine this.trans ?_
      simp only [δ]
      rw [mul_div_assoc',div_le_iff₀ (by positivity)]
      nlinarith
    show ((g i ((lay x:ℝ)/n)-g i xb)*(chiB L b x*y x))^2 ≤ ε'^2*(chiB L b x*y x)^2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg' 2
  have hblk := sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin (n+2)))) => blk b
  have mass : ∑ b : Fin (n+2),∑ x,(chiB (n:=n) (M:=M) L b x*y x)^2=∑ x,y x^2 := by
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [show y x^2=(∑ b,chiB (n:=n) (M:=M) L b x^2)*y x^2 by rw [chiB_sum hL,one_mul],sum_mul]
    exact sum_congr rfl fun b _ => by ring
  rw [← mul_sum,mass] at hblk
  have hy0 : 0 ≤ ∑ x,y x^2 := sum_nonneg fun x _ => sq_nonneg _
  have hf0 : 0 ≤ ∑ x : SlabCoord (Site n M),(if faceDepth (jSite x)<R then y x^2 else 0) :=
    sum_nonneg fun x _ => by split_ifs <;> positivity
  have Kc : (∑ i,(fun _ => B) i*∑ j,∑ s,‖c i j s‖)=K := rfl
  rw [Kc] at E
  have a1 := neg_abs_le (∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z)
  have a2 : S*ε'*∑ x,y x^2 ≤ ζ/2*∑ x,y x^2 := mul_le_mul_of_nonneg_right hSε hy0
  have a3 : K*(4*Real.pi^2*R^2/L^2*∑ x,y x^2) ≤ ζ/2*∑ x,y x^2 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLK hy0
  nlinarith

end

/-- **(P1) on one leg, uniform in the position factors.** -/
theorem p1_leg_U {ι : Type} [Fintype ι] (A : ι → Bool → SlabWave → ℝ) (hA : ∀ i s,Continuous (A i s))
    {ζ : ℝ} (hζ : 0<ζ) {B Lg : ℝ} (hB' : 0 ≤ B) (hLg : 0 ≤ Lg) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ g : ι → ℝ → ℝ,(∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,|g i u| ≤ B) →
    (∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,∀ v ∈ Set.Icc (0:ℝ) 1,|g i u-g i v| ≤ Lg*|u-v|) →
    (∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g i u*A i s k) →
    ∀ n ≥ N,∀ M (_ : NeZero M) (y : SlabCoord (Site n M) → ℝ),
      -ζ*∑ x,y x^2-C*bil (faceBand R) y y ≤ bil (quantSymC g A) y y := by
  classical
  set q : ℝ := (Fintype.card ι : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  set ε1 := ζ/(3*(q*B+1))
  have hε1 : 0<ε1 := by positivity
  set m := q*B*ε1
  have hm : m ≤ ζ/3 := by
    simp only [m,ε1]; rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hm0 : 0 ≤ m := by positivity
  -- uniform approximation of the wave-number factors
  have ap : ∀ i s,∃ T : trigAlg,∀ k,‖(T : SlabWave → ℝ) k-A i s k‖<ε1 := fun i s =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints trigAlg trigAlg_sep _ (hA i s) ε1 hε1
  choose T hT using ap
  have hTp : ∀ i s,PWSum (T i s : SlabWave → ℝ) := fun i s => trigAlg_pwsum (T i s).2
  choose H a ha using fun i s => pwsum_exp (hTp i s)
  set Hall : Finset (ℤ × ℤ × ℤ) := insert 0 (univ.biUnion fun p : ι × Bool => H p.1 p.2)
  have hsub : ∀ i s,H i s ⊆ Hall := fun i s e he =>
    mem_insert_of_mem (mem_biUnion.mpr ⟨(i,s),mem_univ _,he⟩)
  set κ := {e // e ∈ Hall}
  set hh : Option ι → κ → ℤ × ℤ × ℤ := fun _ e => e.val
  set cc : Option ι → κ → Bool → ℂ := fun o e s => match o with
    | none => if e.val=0 then (m:ℂ) else 0
    | some i => if e.val ∈ H i s then a i s e.val else 0
  have tsome : ∀ i s k,∑ e : κ,cc (some i) e s*pw (hh (some i) e) k=((T i s : SlabWave → ℝ) k:ℂ) := by
    intro i s k
    rw [ha i s k]
    simp only [cc,hh]
    rw [sum_coe_sort Hall (fun e => (if e ∈ H i s then a i s e else 0)*pw e k)]
    simp only [ite_mul,zero_mul]
    rw [sum_ite_mem,inter_eq_right.mpr (hsub i s)]
  have tnone : ∀ s k,∑ e : κ,cc none e s*pw (hh none e) k=(m:ℂ) := by
    intro s k
    simp only [cc,hh]
    rw [sum_coe_sort Hall (fun e => (if e=0 then (m:ℂ) else 0)*pw e k)]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_insert_self,if_true,pw_zero,mul_one,Hall]
  obtain ⟨R,N,C,hC,hP⟩ := p1_trig_U cc hh (ζ:=ζ/3) (by positivity) (B:=max 1 B)
    (zero_le_one.trans (le_max_left _ _)) hLg
  refine ⟨R,N,C,hC,fun g hB hLip hpos n hn M _ y => ?_⟩
  set gg : Option ι → ℝ → ℝ := fun o => match o with
    | none => fun _ => 1
    | some i => g i
  -- positivity of the trigonometric family
  have hpos' : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ (s : Bool) (k : SlabWave),
      0 ≤ ∑ o,gg o u*(∑ e,cc o e s*pw (hh o e) k).re := by
    intro u hu s k
    rw [Fintype.sum_option]
    simp only [tnone,tsome,Complex.ofReal_re,gg,one_mul]
    have : ∀ i,g i u*A i s k-B*ε1 ≤ g i u*(T i s : SlabWave → ℝ) k := fun i => by
      have e1 := hT i s k; rw [Real.norm_eq_abs] at e1
      have e2 := hB i u hu
      have : |g i u*((T i s : SlabWave → ℝ) k-A i s k)| ≤ B*ε1 := by
        rw [abs_mul]; exact mul_le_mul e2 e1.le (abs_nonneg _) hB'
      have := neg_abs_le (g i u*((T i s : SlabWave → ℝ) k-A i s k))
      nlinarith
    have s1 := sum_le_sum fun i (_ : i ∈ univ) => this i
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at s1
    have := hpos u hu s k
    simp only [m,q] at *
    nlinarith
  have hggB : ∀ o,∀ u ∈ Set.Icc (0:ℝ) 1,|gg o u| ≤ max 1 B := fun o u hu => by
    rcases o with _|i
    · show |(1:ℝ)| ≤ max 1 B; rw [abs_one]; exact le_max_left _ _
    · exact (hB i u hu).trans (le_max_right _ _)
  have hggL : ∀ o,∀ u ∈ Set.Icc (0:ℝ) 1,∀ v ∈ Set.Icc (0:ℝ) 1,|gg o u-gg o v| ≤ Lg*|u-v| :=
    fun o u hu v hv => by
    rcases o with _|i
    · show |(1:ℝ)-1| ≤ Lg*|u-v|; rw [sub_self,abs_zero]; positivity
    · exact hLip i u hu v hv
  have P := hP gg hggB hggL hpos' n hn M ‹_› y
  rw [← faceBand_bil] at P
  have hnpos : (0:ℝ)<n ∨ n=0 := by rcases Nat.eq_zero_or_pos n with h|h; right; exact h; left; exact_mod_cast h
  -- the trigonometric quantization
  have qs : bil (quantSym (n:=n) (M:=M) gg cc hh) y y=
      m*∑ x,y x^2+∑ i,(1/2)*(bil (polMat (trigSym (cc (some i)) (hh (some i)))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (trigSym (cc (some i)) (hh (some i)))) y (fun x => g i ((lay x:ℝ)/n)*y x)) := by
    rw [quantSym_bil,Fintype.sum_option]
    congr 1
    have tc : trigSym (n:=n) (M:=M) (cc none) (hh none)=fun _ => (m:ℂ) := by
      funext β; exact tnone β.2 (gwv β.1)
    rw [tc]
    simp only [gg,one_mul]
    rw [polMat_const_bil]; ring
  have qc : bil (quantSymC (n:=n) (M:=M) g A) y y=∑ i,(1/2)*(bil (polMat (sampleSym (A i))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (sampleSym (A i))) y (fun x => g i ((lay x:ℝ)/n)*y x)) := by
    unfold quantSymC; rw [bil_fsum]; exact sum_congr rfl fun i _ => symJ_bil _ _ _
  -- the approximation error
  have lay01 : ∀ x : SlabCoord (Site n M),((lay x:ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := fun x => by
    rcases hnpos with h|h
    · exact ⟨by positivity,by rw [div_le_one h]; exact_mod_cast lay_le x⟩
    · have : (n:ℝ)=0 := by exact_mod_cast h
      simp only [this,div_zero]; exact ⟨le_refl _,zero_le_one⟩
  set Y := Real.sqrt (∑ x,y x^2)
  have hY : ∑ x,y x^2=Y^2 := (Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg _)).symm
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have gy : ∀ i,∑ x,(g i ((lay x:ℝ)/n)*y x)^2 ≤ (B*Y)^2 := fun i => by
    rw [mul_pow,← hY,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i _ (lay01 x)) 2
  have dσ : ∀ i (β : SlabGrid n M × Bool),‖sampleSym (n:=n) (M:=M) (A i) β-trigSym (cc (some i)) (hh (some i)) β‖ ≤ ε1 := fun i β => by
    simp only [sampleSym,trigSym]
    rw [tsome i β.2 (gwv β.1),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (hT i β.2 (gwv β.1)).le
  have diff : ∀ i,|(1/2)*(bil (polMat (sampleSym (A i))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (sampleSym (A i))) y (fun x => g i ((lay x:ℝ)/n)*y x))-
      (1/2)*(bil (polMat (trigSym (cc (some i)) (hh (some i)))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (trigSym (cc (some i)) (hh (some i)))) y (fun x => g i ((lay x:ℝ)/n)*y x))| ≤ ε1*B*Y^2 := by
    intro i
    have e : ∀ u v : SlabCoord (Site n M) → ℝ,bil (polMat (sampleSym (A i))) u v-bil (polMat (trigSym (cc (some i)) (hh (some i)))) u v=
        bil (polMat (sampleSym (A i)-trigSym (cc (some i)) (hh (some i)))) u v := fun u v => by
      rw [← bil_sub,polMat_sub]
    have k1 := abs_bil_le (σ:=sampleSym (A i)-trigSym (cc (some i)) (hh (some i))) (dσ i) hε1.le (fun x => g i ((lay x:ℝ)/n)*y x) y (by positivity) hY0 (gy i) hY.le
    have k2 := abs_bil_le (σ:=sampleSym (A i)-trigSym (cc (some i)) (hh (some i))) (dσ i) hε1.le y (fun x => g i ((lay x:ℝ)/n)*y x) hY0 (by positivity) hY.le (gy i)
    rw [← e] at k1 k2
    rw [show ∀ p q r t : ℝ,(1/2)*(p+q)-(1/2)*(r+t)=(1/2)*((p-r)+(q-t)) by intros; ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have := abs_add_le (bil (polMat (sampleSym (A i))) (fun x => g i ((lay x:ℝ)/n)*y x) y-
        bil (polMat (trigSym (cc (some i)) (hh (some i)))) (fun x => g i ((lay x:ℝ)/n)*y x) y)
      (bil (polMat (sampleSym (A i))) y (fun x => g i ((lay x:ℝ)/n)*y x)-
        bil (polMat (trigSym (cc (some i)) (hh (some i)))) y (fun x => g i ((lay x:ℝ)/n)*y x))
    nlinarith
  have low : ∀ i,-(ε1*B*Y^2) ≤ (1/2)*(bil (polMat (sampleSym (A i))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (sampleSym (A i))) y (fun x => g i ((lay x:ℝ)/n)*y x))-
      (1/2)*(bil (polMat (trigSym (cc (some i)) (hh (some i)))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
        bil (polMat (trigSym (cc (some i)) (hh (some i)))) y (fun x => g i ((lay x:ℝ)/n)*y x)) :=
    fun i => (neg_le_neg (diff i)).trans (neg_abs_le _)
  have sl := sum_le_sum fun i (_ : i ∈ univ) => low i
  rw [sum_sub_distrib,sum_neg_distrib,sum_const,card_univ,nsmul_eq_mul] at sl
  rw [qc]
  rw [qs] at P
  have em : (Fintype.card ι:ℝ)*(ε1*B*Y^2)=m*∑ x,y x^2 := by rw [hY]; simp only [m,q]; ring
  rw [em] at sl
  have y0 : 0 ≤ ∑ x,y x^2 := sum_nonneg fun x _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hm y0
  nlinarith

/-- **(P1) on the tensors, uniform in the position factors.** -/
theorem p1_ten_U {ι : Type} [Fintype ι] (A : ι → Bool → SlabWave → ℝ) (hA : ∀ i s,Continuous (A i s))
    {ζ : ℝ} (hζ : 0<ζ) {B Lg : ℝ} (hB' : 0 ≤ B) (hLg : 0 ≤ Lg) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ g : ι → ℝ → ℝ,(∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,|g i u| ≤ B) →
    (∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,∀ v ∈ Set.Icc (0:ℝ) 1,|g i u-g i v| ≤ Lg*|u-v|) →
    (∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g i u*A i s k) → ∀ n ≥ N,∀ M (_ : NeZero M) (j : ℕ) (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      S.PosSemidef → ∀ (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      -ζ*wLeg S r 1 Z-C*wLeg S r (faceBand R) Z ≤ wLeg S r (quantSymC g A) Z := by
  obtain ⟨R,N,C,hC,hP⟩ := p1_leg_U A hA hζ hB' hLg
  refine ⟨R,N,C,hC,fun g hB hLip hpos n hn M _ j S hS r Z => ?_⟩
  have L := leg_lift (fun _ => S) (fun _ => hS) r ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) (quantSymC g A)
    (fun v => by rw [bil_sub,bil_smul,bil_smul,bil_one_sq]; have := hP g hB hLip hpos n hn M ‹_› v; linarith) Z
  have e : inner ℝ (prodOp (Function.update (fun _ => S) r 1) (legOp ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) r Z)) Z=
      wLeg S r ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) Z := rfl
  rw [e,wLeg_sub,wLeg_smul,wLeg_smul] at L
  exact (le_of_eq (by ring)).trans L

end
end SlabHeat3D
