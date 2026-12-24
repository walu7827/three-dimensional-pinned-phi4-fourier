import SlabHeat3D.M4RetJKer
import SlabHeat3D.M4Ret2Ten
import SlabHeat3D.M4GrLoc2

/-!
# M4, le:dir-return, second line: the off-diagonal polarization part as a commutator

directional.tex (P2): "off-diagonal polarization terms are removed by the commutator argument of
Lemma le:gr-loc, also in the presence of a fixed diagonal weight on another leg". For any real
one-leg matrix acting on the eigenbasis `e_{k,s}` within each wave number,
`A e_{k,s}^*=∑_{s'}c(k,s,s')e_{k,s'}^*`, the matrix is the polarization diagonal multiplier plus a
commutator with the periodic generator: `A=[c(k,s,s)]+[J,H_c]` (`act_decomp`), with `H_c` the
off-diagonal symbol divided by `i(λ_{k,s}-λ_{k,\bar s})=±2iΩ`, as `cut_decomp` for the first line.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν : ℝ}

/-- The off-diagonal symbol over `±2iΩ`. -/
def offC (ν : ℝ) (c : SlabGrid n M → Bool → Bool → ℂ) (β : SlabGrid n M × Bool) : ℂ :=
  c β.1 β.2 (!β.2)/(Complex.I*(lam ν β-lam ν (flipS β):ℝ))

/-- The polarization diagonal. -/
def dgC (c : SlabGrid n M → Bool → Bool → ℂ) (β : SlabGrid n M × Bool) : ℂ := c β.1 β.2 β.2

def HcC (ν : ℝ) (c : SlabGrid n M → Bool → Bool → ℂ) : Matrix J J ℂ :=
  fun x y => ∑ β,offC ν c β*pe β x*conj (pe (flipS β) y)

/-- The real off-diagonal matrix `H_c`. -/
def HmC (ν : ℝ) (c : SlabGrid n M → Bool → Bool → ℂ) : Matrix J J ℝ := fun x y => (HcC ν c x y).re

variable {c : SlabGrid n M → Bool → Bool → ℂ} (hc : ∀ k s s',c (-k) (!s) (!s')=conj (c k s s'))
include hc

theorem offC_flip (β : SlabGrid n M × Bool) : offC ν c (flipB β)=conj (offC ν c β) := by
  unfold offC
  rw [← flip_comm,lam_flipB,lam_flipB]
  have : (flipB β).1=-β.1 := rfl
  have h2 : (flipB β).2=!β.2 := rfl
  rw [this,h2,hc,map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1; ring

theorem dgC_flip (β : SlabGrid n M × Bool) : dgC c (flipB β)=conj (dgC c β) := hc β.1 β.2 β.2

theorem HcC_real (x y : J) : conj (HcC ν c x y)=HcC ν c x y := by
  unfold HcC
  rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
  refine sum_congr rfl fun β _ => ?_
  rw [offC_flip hc,← pe_conj,← flip_comm,← pe_conj]
  simp only [map_mul,Complex.conj_conj]

theorem HmC_cast (x y : J) : ((HmC ν c x y:ℝ):ℂ)=HcC ν c x y :=
  Complex.conj_eq_iff_re.mp (HcC_real hc x y)

theorem HmC_act (β : SlabGrid n M × Bool) (y : J) :
    ∑ x,conj (pe β x)*(HmC ν c x y:ℂ)=offC ν c β*conj (pe (flipS β) y) := by
  simp only [HmC_cast hc,HcC,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(offC ν c β'*pe β' x*conj (pe (flipS β') y))=
      offC ν c β'*conj (pe (flipS β') y)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true]

omit hc in
theorem offC_spec (hν : 0<ν) (β : SlabGrid n M × Bool) :
    c β.1 β.2 (!β.2)=Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ)*offC ν c β := by
  have hW0 : 0<bareFrequency ν (gridPoint 0 β.1) := hν.trans_le (omega_ge hν _)
  have hne : Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ) ≠ 0 := by
    rw [lam_flip]
    refine mul_ne_zero Complex.I_ne_zero ?_
    rw [Complex.ofReal_ne_zero]
    have : waveSign β.2 ≠ 0 := by cases β.2 <;> simp [waveSign]
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hW0.ne'
  rw [offC,mul_div_cancel₀ _ hne]

/-- **A wave-diagonal one-leg matrix is its polarization diagonal plus `[J,H_c]`.** -/
theorem act_decomp (hν : 0<ν) {A : Matrix J J ℝ}
    (hA : ActL pe A fun β β' => if β'.1=β.1 then c β.1 β.2 β'.2 else 0) :
    A=multM (dgC c)+(perGen ν n M*HmC ν c-HmC ν c*perGen ν n M) := by
  have hJ := leftEig_of_skew (perGen_tr (n:=n) (M:=M) hν) (perGen_eig (n:=n) (M:=M) hν)
  have hD := multM_left (dgC_flip hc)
  have act2 : ∀ β y,∑ x,conj (pe β x)*(A x y:ℂ)=c β.1 β.2 β.2*conj (pe β y)+
      c β.1 β.2 (!β.2)*conj (pe (flipS β) y) := by
    intro β y
    rw [hA β y,Fintype.sum_prod_type,
      Finset.sum_eq_single β.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true,Fintype.sum_bool,flipS]
    rcases β with ⟨k,s⟩
    cases s <;> simp only [Bool.not_false,Bool.not_true] <;> ring
  refine mat_ext fun β y => ?_
  rw [act2]
  have e1 : ∑ x,conj (pe β x)*(((perGen ν n M*HmC (n:=n) (M:=M) ν c : Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ z,(∑ x,conj (pe β x)*(perGen ν n M x z:ℂ))*(HmC (n:=n) (M:=M) ν c z y:ℂ) := by
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  have e2 : ∑ x,conj (pe β x)*(((HmC (n:=n) (M:=M) ν c*perGen ν n M : Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ z,(∑ x,conj (pe β x)*(HmC (n:=n) (M:=M) ν c x z:ℂ))*(perGen ν n M z y:ℂ) := by
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  have e3 : ∑ z,(∑ x,conj (pe β x)*(perGen ν n M x z:ℂ))*(HmC (n:=n) (M:=M) ν c z y:ℂ)=
      Complex.I*lam ν β*(offC ν c β*conj (pe (flipS β) y)) := by
    simp only [hJ β,mul_assoc,← mul_sum,HmC_act hc]
  have e4 : ∑ z,(∑ x,conj (pe β x)*(HmC (n:=n) (M:=M) ν c x z:ℂ))*(perGen ν n M z y:ℂ)=
      offC ν c β*(Complex.I*lam ν (flipS β)*conj (pe (flipS β) y)) := by
    simp only [HmC_act hc,mul_assoc,← mul_sum,hJ (flipS β)]
  have e0 : ∑ x,conj (pe β x)*(((multM (dgC c)+(perGen ν n M*HmC ν c-HmC ν c*perGen ν n M) :
      Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ x,conj (pe β x)*(multM (n:=n) (M:=M) (dgC c) x y:ℂ)+
      (∑ x,conj (pe β x)*(((perGen ν n M*HmC (n:=n) (M:=M) ν c : Matrix J J ℝ) x y:ℝ):ℂ)-
        ∑ x,conj (pe β x)*(((HmC (n:=n) (M:=M) ν c*perGen ν n M : Matrix J J ℝ) x y:ℝ):ℂ)) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.add_apply,Matrix.sub_apply]; push_cast; ring
  rw [e0,hD β y,e1,e2,e3,e4,offC_spec (c:=c) hν β]
  simp only [dgC]
  push_cast
  ring

omit hc in
/-- **The coefficients of a real matrix are conjugation symmetric**: `S(\bar β,\bar β')=\overline{S(β,β')}`. -/
theorem actL_flip {A : Matrix J J ℝ} {S : SlabGrid n M × Bool → SlabGrid n M × Bool → ℂ} (hA : ActL pe A S)
    (β β' : SlabGrid n M × Bool) : S (flipB β) (flipB β')=conj (S β β') := by
  have key : ∀ y,∑ γ,(S (flipB β) γ-conj (S β (flipB γ)))*conj (pe γ y)=0 := by
    intro y
    have h1 := hA (flipB β) y
    have h2 := congrArg conj (hA β y)
    simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj] at h2
    have e1 : ∑ x,conj (pe (flipB β) x)*(A x y:ℂ)=∑ x,pe β x*(A x y:ℂ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← pe_conj,Complex.conj_conj]
    have e2 : ∑ γ,conj (S β γ)*pe γ y=∑ γ,conj (S β (flipB γ))*conj (pe γ y) := by
      rw [← (flipB (n:=n) (M:=M)).sum_comp]
      refine sum_congr rfl fun γ _ => ?_
      rw [← pe_conj]
    rw [sum_congr rfl fun γ _ => sub_mul _ _ _,sum_sub_distrib,← h1,e1,← e2]
    have : ∑ x,pe β x*(A x y:ℂ)=∑ γ,conj (S β γ)*pe γ y := by
      rw [← h2]
    rw [this,sub_self]
  have h := congrArg (fun F : J → ℂ => ∑ y,F y*pe (flipB β') y) (funext key)
  simp only [sum_mul,zero_mul,sum_const_zero] at h
  rw [sum_comm] at h
  have e : ∀ γ,∑ y,(S (flipB β) γ-conj (S β (flipB γ)))*conj (pe γ y)*pe (flipB β') y=
      (S (flipB β) γ-conj (S β (flipB γ)))*(if γ=flipB β' then 1 else 0) := by
    intro γ
    rw [← pe_orth γ (flipB β'),mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [e,mul_ite,mul_one,mul_zero,sum_ite_eq',Finset.mem_univ,if_true] at h
  have hf : flipB (n:=n) (M:=M) (flipB β')=β' := (flipB (n:=n) (M:=M)).left_inv β'
  rw [hf] at h
  exact sub_eq_zero.mp h

omit hc in
theorem wave_flip {A : Matrix J J ℝ} (hA : ActL pe A fun β β' => if β'.1=β.1 then c β.1 β.2 β'.2 else 0)
    (k : SlabGrid n M) (s s' : Bool) : c (-k) (!s) (!s')=conj (c k s s') := by
  have h := actL_flip hA (k,s) (k,s')
  simpa [flipB] using h

/-- The wave-diagonal coefficients of the cut three-link return. -/
def c3 (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℂ) (T : ℝ) (k : SlabGrid n M) (s s' : Bool) : ℂ :=
  conj (energyPolar s true)*energyPolar s' true*sym3 ν g T k s'

omit hc in
/-- **The cut three-link return is its polarization diagonal plus `[J,H]`.** -/
theorem cut3_dec (hν : 0<ν) {g : Fin 3 → Bool → SlabWave → ℂ} (hg : ∀ l s k,g l (!s) (-k)=conj (g l s k))
    (T : ℝ) : cut3 (n:=n) (M:=M) ν g T=polMat (dgC (c3 ν g T))+
      (perGen ν n M*HmC ν (c3 ν g T)-HmC ν (c3 ν g T)*perGen ν n M) := by
  have hA := cut3_act (n:=n) (M:=M) hν hg T
  exact act_decomp (wave_flip hA) hν hA

omit hc in
theorem legOp_polMat_le {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) {j : ℕ}
    (i : Fin j) (Z : Ten J j) : ‖legOp (polMat σ) i Z‖ ≤ S*‖Z‖ :=
  norm_legOp_le _ i hS0 (fun v => by simpa [mulVec,dotProduct] using polMat_vec hS hS0 v) Z

omit hc in
set_option maxHeartbeats 1000000 in
/-- **One leg, bilinear, exact off-diagonal part**: the cut three-link return against
`[\frac16ρ^T(-k)]` is the commutator `[J,H]` up to the diagonal error. -/
theorem cut3_pair_comm (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G Lg : ℝ} (w : WtOK ν g G) (hLg : 0 ≤ Lg)
    (hL : ∀ l b x y,|g l b x-g l b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ l s k,g l (!s) (-k)=g l s k)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) {j : ℕ} (i : Fin j) (W Z : Ten J j) :
    |inner ℝ W (legOp (cut3 (n:=n) (M:=M) ν (fun l b => rcw (g l b)) T) i Z)-
        inner ℝ W (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν g T s (-k))) i Z)-
        inner ℝ W (legOp (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g l b)) T)-
          HmC ν (c3 ν (fun l b => rcw (g l b)) T)*perGen ν n M) i Z)| ≤
      (1/2)*(T*rate3 ν G Lg T N)*(‖W‖*‖Z‖) := by
  have hgc : ∀ l s k,rcw (g l (!s)) (-k)=conj (rcw (g l s) k) := fun l s k => by
    simp only [rcw,Complex.conj_ofReal,hg]
  rw [cut3_dec p hgc T,legOp_add,ContinuousLinearMap.add_apply,inner_add_right]
  have e : ∀ a b c : ℝ,a+c-b-c=a-b := fun a b c => by ring
  rw [e,← inner_sub_right,← ContinuousLinearMap.sub_apply,← legOp_sub,polMat_sub]
  have hd : ∀ β : SlabGrid n M × Bool,‖(dgC (c3 (n:=n) (M:=M) ν (fun l b => rcw (g l b)) T)-
      sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν g T s (-k)) β‖ ≤ (1/2)*(T*rate3 ν G Lg T N) := fun β =>
    cut3_diag p w hLg hL hT hn hM β.1 β.2
  have h0 : 0 ≤ (1/2)*(T*rate3 ν G Lg T N) := (norm_nonneg _).trans (hd (0,true))
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖W‖*((1/2)*(T*rate3 ν G Lg T N)*‖Z‖) :=
        mul_le_mul_of_nonneg_left (legOp_polMat_le hd h0 i Z) (norm_nonneg _)
    _ = _ := by ring

omit hc in
/-- **The pairing of one leg, exact off-diagonal part**: the integrated weighted return against the
frozen readout `∑_{\vec r}⟨φ_{\vec r}Y,[\frac16ρ^T_{\vec r}(-k)]Y⟩` plus the frozen commutator
`⟨Y,(∑_{\vec r}φ_{\vec r}[J,H_{\vec r}])_iY⟩`. -/
theorem ret2_pairC (hν : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ)
    (g : ι → Bool → SlabWave → ℝ) {G Lg : ℝ} (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) G) (hLg : 0 ≤ Lg)
    (hL : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) (K : Matrix J J ℝ) {j : ℕ} (i : Fin j)
    (Y : Ten J j) {E1 : ℝ}
    (hK : ‖legOp (K-∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
      cut3 ν (fun l b => rcw (g (r l) b)) T) i Y‖ ≤ E1) :
    |inner ℝ Y (legOp K i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
        (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν (fun l => g (r l)) T s (-k))) i Y)-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)| ≤
      ‖Y‖*E1+∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν G Lg T N)*
        (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y‖*‖Y‖) := by
  set Φ : (Fin 3 → ι) → Matrix J J ℝ := fun r => posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
  set Cm : (Fin 3 → ι) → Matrix J J ℝ := fun r => perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
    HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M
  have move : ∀ (r : Fin 3 → ι) (X : Matrix J J ℝ),inner ℝ Y (legOp (Φ r*X) i Y)=
      inner ℝ (legOp (Φ r) i Y) (legOp X i Y) := by
    intro r X
    rw [← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp (Φ r)]
    simp only [Φ,posJ_tr]
  have hsplit : inner ℝ Y (legOp K i Y)=inner ℝ Y (legOp (K-∑ r,Φ r*cut3 ν (fun l b => rcw (g (r l) b)) T) i Y)+
      ∑ r,inner ℝ (legOp (Φ r) i Y) (legOp (cut3 ν (fun l b => rcw (g (r l) b)) T) i Y) := by
    rw [legOp_sub,ContinuousLinearMap.sub_apply,inner_sub_right,legOp_sum,ContinuousLinearMap.sum_apply,
      inner_sum,Finset.sum_congr rfl fun r _ => move r _]
    ring
  have hC : inner ℝ Y (legOp (∑ r,Φ r*Cm r) i Y)=∑ r,inner ℝ (legOp (Φ r) i Y) (legOp (Cm r) i Y) := by
    rw [legOp_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.sum_congr rfl fun r _ => move r _]
  rw [hC,hsplit]
  have e : ∀ (a : ℝ) (b c d : (Fin 3 → ι) → ℝ),a+∑ r,b r-∑ r,c r-∑ r,d r=a+∑ r,(b r-c r-d r) := by
    intro a b c d; rw [sum_sub_distrib,sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  · exact cut3_pair_comm hν (w r) hLg (fun l b x y => hL (r l) b x y) (fun l s k => hg (r l) s k) hT hn hM i _ _

end
end SlabHeat3D
