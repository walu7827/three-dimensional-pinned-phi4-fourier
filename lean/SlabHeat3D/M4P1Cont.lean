import SlabHeat3D.M4P1
import SlabHeat3D.M4DirTransTen

/-!
# M4: precision (P1) for continuous symbols, one leg and tensors

directional.tex, (P1): "approximate each wave-number factor uniformly" (Stone–Weierstrass in the
trigonometric algebra), then the trigonometric case `p1_trig`. `[a]_i` (`quantSymC`) is the symmetric
product of the position factors and the periodically sampled wave-number factors. On the tensors the
form lifts leg by leg with a positive semidefinite weight on the other legs ("uniform in the other
legs as Hilbert labels").
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A trigonometric sum written over its distinct exponents. -/
theorem pwsum_exp {T : SlabWave → ℝ} (hT : PWSum T) :
    ∃ (H : Finset (ℤ × ℤ × ℤ)) (a : ℤ × ℤ × ℤ → ℂ),∀ k,(T k:ℂ)=∑ e ∈ H,a e*pw e k := by
  obtain ⟨ι,F,c,h,hk⟩ := hT
  classical
  refine ⟨F.image h,fun e => ∑ x ∈ F with h x=e,c x,fun k => ?_⟩
  rw [hk k,← sum_fiberwise_of_maps_to (g:=h) (t:=F.image h) (fun x hx => mem_image_of_mem h hx)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem polMat_sub (σ τ : SlabGrid n M × Bool → ℂ) : polMat (n:=n) (M:=M) σ-polMat τ=polMat (σ-τ) := by
  ext x y
  simp only [polMat,polMatC,sub_apply,Pi.sub_apply,sub_mul,sum_sub_distrib,Complex.sub_re]

theorem symJ_bil (c : ℝ → ℝ) (P : Matrix J J ℝ) (y : J → ℝ) :
    bil ((1/2:ℝ) • (posJ (n:=n) (M:=M) c*P+P*posJ c)) y y=
      (1/2)*(bil P (fun x => c ((lay x:ℝ)/n)*y x) y+bil P y (fun x => c ((lay x:ℝ)/n)*y x)) := by
  rw [bil_smul,bil_add,posJ_diag,bil_diag_left,bil_diag_right]

theorem abs_bil_le {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) (u v : J → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∑ x,u x^2 ≤ a^2) (hv : ∑ x,v x^2 ≤ b^2) :
    |bil (polMat σ) u v| ≤ S*a*b := by
  have k := polMat_bil_sq hS u v
  have k2 : (bil (polMat σ) u v)^2 ≤ (S*a*b)^2 := by
    refine k.trans ?_
    have u0 : 0 ≤ ∑ x,u x^2 := sum_nonneg fun x _ => sq_nonneg _
    have v0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun x _ => sq_nonneg _
    calc S^2*(∑ x,u x^2)*(∑ x,v x^2) ≤ S^2*a^2*b^2 := by gcongr
      _=(S*a*b)^2 := by ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

/-- **`[a]_i`**: the symmetric product of the position factors and the sampled wave-number factors. -/
def quantSymC {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ) : Matrix J J ℝ :=
  ∑ i,(1/2:ℝ) • (posJ (g i)*polMat (sampleSym (A i))+polMat (sampleSym (A i))*posJ (g i))

/-- The faceband `E_R`. -/
def faceBand (R : ℕ) : Matrix J J ℝ := diagonal fun x => if faceDepth (jSite x)<R then 1 else 0

theorem faceBand_bil (R : ℕ) (y : J → ℝ) :
    bil (faceBand (n:=n) (M:=M) R) y y=∑ x,(if faceDepth (jSite x)<R then y x^2 else 0) := by
  unfold bil faceBand
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x (fun z _ hz => by rw [diagonal_apply_ne _ (Ne.symm hz)]; ring) (by simp)]
  rw [diagonal_apply_eq]; split_ifs <;> ring

theorem polMat_const_bil (m : ℝ) (y : J → ℝ) : bil (polMat (n:=n) (M:=M) fun _ => (m:ℂ)) y y=m*∑ x,y x^2 := by
  rw [polMat_bil,← coef_parseval,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [mul_assoc,mul_comm (conj _),Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **(P1) on one leg**: `g_i` continuous on `[0,1]`, `A_i(s,·)` continuous on the torus,
`∑_ig_i(x)A_i(s,k)≥0`; then `⟨y,[a]y⟩≥-ζ‖y‖^2-C⟨y,E_Ry⟩` for `n≥N`. -/
theorem p1_leg {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (hg : ∀ i,ContinuousOn (g i) (Set.Icc 0 1))
    (A : ι → Bool → SlabWave → ℝ) (hA : ∀ i s,Continuous (A i s))
    (hpos : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g i u*A i s k) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) (y : SlabCoord (Site n M) → ℝ),
      -ζ*∑ x,y x^2-C*bil (faceBand R) y y ≤ bil (quantSymC g A) y y := by
  classical
  -- a bound for the position factors
  set F : ℝ → (ι → ℝ) := fun u i => g i u
  have hF : ContinuousOn F (Set.Icc 0 1) := continuousOn_pi.mpr hg
  obtain ⟨B0,hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  set B := max B0 0
  have hB : ∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,|g i u| ≤ B := fun i u hu =>
    ((norm_le_pi_norm (F u) i).trans (hB0 u hu)).trans (le_max_left _ _)
  have hB' : 0 ≤ B := le_max_right _ _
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
  set gg : Option ι → ℝ → ℝ := fun o => match o with
    | none => fun _ => 1
    | some i => g i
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
  have hgg : ∀ o,ContinuousOn (gg o) (Set.Icc 0 1) := fun o => by
    rcases o with _|i
    · exact continuousOn_const
    · exact hg i
  obtain ⟨R,N,C,hC,hP⟩ := p1_trig gg hgg cc hh hpos' (ζ:=ζ/3) (by positivity)
  refine ⟨R,N,C,hC,fun n hn M _ y => ?_⟩
  have P := hP n hn M ‹_› y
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

theorem bil_one_sq {X : Type*} [Fintype X] [DecidableEq X] (y : X → ℝ) : bil (1 : Matrix X X ℝ) y y=∑ x,y x^2 := by
  unfold bil; refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x (fun z _ hz => by rw [one_apply_ne (Ne.symm hz)]; ring) (by simp),one_apply_eq]; ring

/-- **(P1) on the tensors** (`W_r(X)=⟨S_{≠r}X_r⟩_Z`, `S≥0` on the other legs): under the hypotheses of
`p1_leg`, `W_r([a])≥-ζW_r(1)-CW_r(E_R)` for `n≥N`, uniformly in `j`, `r`, `S` and `Z`. -/
theorem p1_ten {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (hg : ∀ i,ContinuousOn (g i) (Set.Icc 0 1))
    (A : ι → Bool → SlabWave → ℝ) (hA : ∀ i s,Continuous (A i s))
    (hpos : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g i u*A i s k) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) (j : ℕ) (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      S.PosSemidef → ∀ (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      -ζ*wLeg S r 1 Z-C*wLeg S r (faceBand R) Z ≤ wLeg S r (quantSymC g A) Z := by
  obtain ⟨R,N,C,hC,hP⟩ := p1_leg g hg A hA hpos hζ
  refine ⟨R,N,C,hC,fun n hn M _ j S hS r Z => ?_⟩
  have L := leg_lift (fun _ => S) (fun _ => hS) r ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) (quantSymC g A)
    (fun v => by rw [bil_sub,bil_smul,bil_smul,bil_one_sq]; have := hP n hn M ‹_› v; linarith) Z
  have e : inner ℝ (prodOp (Function.update (fun _ => S) r 1) (legOp ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) r Z)) Z=
      wLeg S r ((-ζ) • (1 : Matrix _ _ ℝ)-C • faceBand R) Z := rfl
  rw [e,wLeg_sub,wLeg_smul,wLeg_smul] at L
  exact (le_of_eq (by ring)).trans L

end
end SlabHeat3D
