import SlabHeat3D.M4GrShiftTele
import SlabHeat3D.M4GrFourierMain
import SlabHeat3D.M4LayerTensor
import SlabHeat3D.BareMultiplier
import SlabHeat3D.BareBranchGrid

/-!
# M4, le:gr-shift, second bound: the periodic identity and `D_T`

growing.tex, le:gr-shift: "On the periodic lattice (gr-P) equals `e^{H𝖩_j}` times the
factor-by-factor sum of the expansion of Lemma gr-fourier, whose norm is at most `Cj`.
Unitarity and the first bound give `‖(e^{H𝖩_j}-I)Z‖≤H‖𝖩_jZ‖`, which is paid. The error
of Lemma gr-fourier multiplies the actual norm `‖Z‖`."

The periodic eigenbasis `e_{k,s}=V^{-1/2}χ_k⊗e_s` (`pe`) is orthonormal and complete;
`J e_{k,s}=is\,Ω(k)e_{k,s}` (`perGen_eig`). In the product basis the coefficients of
`𝒫_j^{per}Z`, `(D_T)_{[j]}Z` and `𝖩_jZ` are those of `Z` multiplied by
`e^{iHΛ_α}∑_ig(α_i)`, `∑_id(α_i)` and `iΛ_α`, `Λ_α=∑_ls_lΩ(α_l)`, where `g` is the
expansion of le:gr-fourier. Hence (`grPper_DT`)
`‖𝒫_j^{per}Z-(D_T)_{[j]}Z‖≤j(B_T+T^{-2})H‖𝖩_jZ‖+jT^{-2}‖Z‖`.

`D_T` is the polarization-diagonal multiplier with symbol `d_s^T(k)`; it is real because
`d^T` is even in each axis and `d_{-s}^T=\overline{d_s^T}` (`Kmat_real`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-! ### The periodic eigenbasis -/

/-- The normalization `V^{-1/2}`. -/
def vc (n M : ℕ) : ℂ := ((Real.sqrt (slabVolume n M))⁻¹ : ℝ)

/-- **The periodic eigenbasis** `e_{k,s}=V^{-1/2}χ_k⊗e_s`. -/
def pe (β : SlabGrid n M × Bool) : J → ℂ :=
  Sum.elim (fun x => vc n M*slabChar β.1 x*energyPolar β.2 false)
    (fun x => vc n M*slabChar β.1 x*energyPolar β.2 true)

theorem vc_sq : conj (vc n M)*vc n M=((slabVolume n M:ℝ):ℂ)⁻¹ := by
  have h := slab_volume_pos (n:=n) (M:=M)
  unfold vc
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt h.le,Complex.ofReal_inv]

theorem polar_orth (s s' : Bool) :
    conj (energyPolar s false)*energyPolar s' false+conj (energyPolar s true)*energyPolar s' true=
      if s=s' then 1 else 0 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  cases s <;> cases s' <;>
    simp only [energyPolar,Bool.false_eq_true,if_false,if_true,map_div₀,map_one,map_neg,
      Complex.conj_ofReal,Complex.conj_I,div_mul_div_comm,e] <;>
    norm_num [Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem slab_char_orth (k k' : SlabGrid n M) :
    ∑ x : I,conj (slabChar k x)*slabChar k' x=if k=k' then (slabVolume n M:ℂ) else 0 := by
  simp_rw [slab_char_conj]
  have := bare_dual_sum (n:=n) (M:=M) k' k
  rw [show ∑ x : I,slabChar k (-x)*slabChar k' x=∑ x : I,slabChar k' x*slabChar k (-x) from
    sum_congr rfl fun x _ => mul_comm _ _,this]
  by_cases h : k=k' <;> simp [h,eq_comm]

theorem pe_orth : Orth (pe (n:=n) (M:=M)) := by
  intro β β'
  rw [Fintype.sum_sum_type]
  simp only [pe,Sum.elim_inl,Sum.elim_inr,map_mul]
  have e : ∀ x : I,conj (vc n M)*conj (slabChar β.1 x)*conj (energyPolar β.2 false)*
        (vc n M*slabChar β'.1 x*energyPolar β'.2 false)+
      conj (vc n M)*conj (slabChar β.1 x)*conj (energyPolar β.2 true)*
        (vc n M*slabChar β'.1 x*energyPolar β'.2 true)=
      (conj (vc n M)*vc n M)*(conj (slabChar β.1 x)*slabChar β'.1 x)*
        (conj (energyPolar β.2 false)*energyPolar β'.2 false+conj (energyPolar β.2 true)*energyPolar β'.2 true) := by
    intro x; ring
  rw [← sum_add_distrib]
  simp only [e,polar_orth,vc_sq,← sum_mul,← mul_sum,slab_char_orth]
  have hV : ((slabVolume n M:ℝ):ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  rcases β with ⟨k,s⟩
  rcases β' with ⟨k',s'⟩
  by_cases hk : k=k' <;> by_cases hs : s=s' <;> simp [hk,hs,hV]

theorem pe_card : Fintype.card (SlabGrid n M × Bool)=Fintype.card J := by
  simp [Fintype.card_prod,Fintype.card_sum,ZMod.card]; ring

theorem pe_compl : Compl (pe (n:=n) (M:=M)) := compl_of_orth pe_orth pe_card

/-! ### Eigenvalues -/

/-- The signed frequency `sΩ(k)`. -/
def lam (ν : ℝ) (β : SlabGrid n M × Bool) : ℝ := waveSign β.2*bareFrequency ν (gridPoint 0 β.1)

theorem polar_rel1 (s : Bool) : -energyPolar s true=Complex.I*(waveSign s:ℂ)*energyPolar s false := by
  cases s <;> simp [energyPolar,waveSign] <;> ring_nf <;> simp [Complex.I_sq]

theorem polar_rel2 (s : Bool) : energyPolar s false=Complex.I*(waveSign s:ℂ)*energyPolar s true := by
  cases s <;> simp [energyPolar,waveSign] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem root_char {ν : ℝ} (hν : 0<ν) (k : SlabGrid n M) (x : I) :
    ∑ y,(bareRoot ν n M x y:ℂ)*slabChar k y=(bareFrequency ν (gridPoint 0 k):ℂ)*slabChar k x := by
  have h := congrFun (bare_root_character (n:=n) (M:=M) hν k) x
  simpa [mulVec,dotProduct,complexStiffness] using h

/-- **`J e_{k,s}=is\,Ω(k)e_{k,s}`.** -/
theorem perGen_eig {ν : ℝ} (hν : 0<ν) (β : SlabGrid n M × Bool) (x : J) :
    ∑ y,(perGen ν n M x y:ℂ)*pe β y=(Complex.I*lam ν β)*pe β x := by
  have hs := bareRoot_symm (n:=n) (M:=M) hν
  have sy : ∀ a b,bareRoot ν n M b a=bareRoot ν n M a b := fun a b => by
    have := congrFun (congrFun hs a) b; simpa using this
  have rc := root_char (n:=n) (M:=M) hν β.1
  rw [Fintype.sum_sum_type]
  rcases x with x|x
  · simp only [perGen,freeDrift,transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₂,pe,Sum.elim_inl,Sum.elim_inr,zero_apply,neg_apply,sy]
    simp only [Complex.ofReal_zero,zero_mul,sum_const_zero,zero_add,Complex.ofReal_neg,neg_mul]
    have : ∑ y,(bareRoot ν n M x y:ℂ)*(vc n M*slabChar β.1 y*energyPolar β.2 true)=
        vc n M*energyPolar β.2 true*∑ y,(bareRoot ν n M x y:ℂ)*slabChar β.1 y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [sum_neg_distrib,this,rc,lam]
    push_cast
    linear_combination (vc n M*(bareFrequency ν (gridPoint 0 β.1):ℂ)*slabChar β.1 x)*polar_rel1 β.2
  · simp only [perGen,freeDrift,transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₂,pe,Sum.elim_inl,Sum.elim_inr,zero_apply,sy]
    simp only [Complex.ofReal_zero,zero_mul,sum_const_zero,add_zero]
    have : ∑ y,(bareRoot ν n M x y:ℂ)*(vc n M*slabChar β.1 y*energyPolar β.2 false)=
        vc n M*energyPolar β.2 false*∑ y,(bareRoot ν n M x y:ℂ)*slabChar β.1 y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this,rc,lam]
    push_cast
    linear_combination (vc n M*(bareFrequency ν (gridPoint 0 β.1):ℂ)*slabChar β.1 x)*polar_rel2 β.2

theorem perGen_tr {ν : ℝ} (hν : 0<ν) : (perGen ν n M)ᵀ=-perGen ν n M := by
  have := perGen_skew (n:=n) (M:=M) hν
  rw [add_eq_zero_iff_eq_neg'] at this
  exact this

/-! ### Left eigen relations and tensor coefficients -/

section generic
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- `A` acts on coefficients by `μ`: `∑_x\overline{e_β(x)}A_{xs}=μ_β\overline{e_β(s)}`. -/
def LeftEig (e : B → J → ℂ) (A : Matrix J J ℝ) (μ : B → ℂ) : Prop :=
  ∀ β s,∑ x,conj (e β x)*(A x s:ℂ)=μ β*conj (e β s)

theorem leftEig_of_skew {e : B → J → ℂ} {S : Matrix J J ℝ} (hS : Sᵀ=-S) {l : B → ℝ}
    (heig : ∀ β x,∑ y,(S x y:ℂ)*e β y=(Complex.I*l β)*e β x) :
    LeftEig e S fun β => Complex.I*l β := by
  intro β s
  have h := heig β s
  have hT : ∀ y,(S s y:ℂ)=-(S y s:ℂ) := by
    intro y
    have := congrFun (congrFun hS y) s
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at this
    rw [this]; push_cast; ring
  simp only [hT,neg_mul,sum_neg_distrib] at h
  have h2 := congrArg conj h
  simp only [map_neg,map_sum,map_mul,Complex.conj_ofReal,Complex.conj_I] at h2
  have : ∑ x,conj (e β x)*(S x s:ℂ)=∑ x,(S x s:ℂ)*conj (e β x) :=
    sum_congr rfl fun x _ => by ring
  rw [this]
  linear_combination -h2

theorem leftEig_mul {e : B → J → ℂ} {A B' : Matrix J J ℝ} {μ μ' : B → ℂ} (hA : LeftEig e A μ)
    (hB : LeftEig e B' μ') : LeftEig e (A*B') fun β => μ β*μ' β := by
  intro β s
  have : ∑ x,conj (e β x)*(((A*B') x s:ℝ):ℂ)=∑ w,(∑ x,conj (e β x)*(A x w:ℂ))*(B' w s:ℂ) := by
    simp only [mul_apply]; push_cast
    simp only [mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by ring
  rw [this]
  simp only [hA β]
  simp only [mul_assoc,← mul_sum,hB β]

/-- **A one-leg operator acts on coefficients by its left eigenvalue.** -/
theorem tcoef_left {e : B → J → ℂ} {A : Matrix J J ℝ} {μ : B → ℂ} (hA : LeftEig e A μ) {j : ℕ} (m : Fin j)
    (Z : Ten J j) (α : Fin j → B) : tcoef e (legOp A m Z) α=μ (α m)*tcoef e Z α := by
  conv_rhs => rw [← sp_eta m α]
  conv_lhs => rw [← sp_eta m α]
  simp only [tcoef,legOp_apply]
  rw [sum_sp m,sum_sp m]
  simp only [sp_self,update_sp,prodVec_sp,map_mul]
  set E' := prodVec e (fun m_1 : {m' // m' ≠ m} => α m_1)
  have l1 : ∑ x,∑ ρ,conj (e (α m) x)*conj (E' ρ)*((∑ s,A x s*Z.ofLp (sp m s ρ) : ℝ) : ℂ)=
      ∑ ρ,∑ s,(∑ x,conj (e (α m) x)*(A x s:ℂ))*(conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ)) := by
    push_cast
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [l1]
  simp only [hA (α m)]
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem tcoef_add (e : B → J → ℂ) {j : ℕ} (Y Y' : Ten J j) (α : Fin j → B) :
    tcoef e (Y+Y') α=tcoef e Y α+tcoef e Y' α := by
  simp only [tcoef,WithLp.ofLp_add,Pi.add_apply]; push_cast
  rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem tcoef_smul (e : B → J → ℂ) {j : ℕ} (c : ℝ) (Y : Ten J j) (α : Fin j → B) :
    tcoef e (c • Y) α=c*tcoef e Y α := by
  simp only [tcoef,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]; push_cast
  rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem tcoef_sub (e : B → J → ℂ) {j : ℕ} (Y Y' : Ten J j) (α : Fin j → B) :
    tcoef e (Y-Y') α=tcoef e Y α-tcoef e Y' α := by
  have := tcoef_add e (Y-Y') Y' α
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem tcoef_sum (e : B → J → ℂ) {j : ℕ} {ι : Type*} (S : Finset ι) (Y : ι → Ten J j) (α : Fin j → B) :
    tcoef e (∑ i ∈ S,Y i) α=∑ i ∈ S,tcoef e (Y i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tcoef]
  | insert a S ha ih => rw [sum_insert ha,sum_insert ha,tcoef_add,ih]

/-- **A product of one-leg operators acts by the product of the multipliers.** -/
theorem tcoef_list {e : B → J → ℂ} {j : ℕ} (A : Fin j → Matrix J J ℝ) (μ : Fin j → B → ℂ)
    (hA : ∀ l,LeftEig e (A l) (μ l)) (Z : Ten J j) (α : Fin j → B) :
    ∀ L : List (Fin j),tcoef e ((L.map fun l => legOp (A l) l).prod Z) α=(L.map fun l => μ l (α l)).prod*tcoef e Z α := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply]
    rw [tcoef_left (hA a),ih]; ring

end generic

/-! ### The periodic propagation and the translations -/

theorem perMat_deriv (ν : ℝ) (t : ℝ) (x s : J) :
    HasDerivAt (fun t => perMat ν n M t x s) (∑ w,perGen ν n M x w*perMat ν n M t w s) t := by
  have h := hasDerivAt_pi.mp (mflow_deriv (perGen ν n M) (Pi.single s 1) t) x
  simpa [mulVec,dotProduct,perMat] using h

theorem perMat_zero (ν : ℝ) (x s : J) : perMat ν n M 0 x s=if x=s then 1 else 0 := by
  simp [perMat,mflow_zero,Pi.single_apply]

/-- **`e^{tJ}` multiplies the coefficients by `e^{itsΩ}`.** -/
theorem perMat_left {ν : ℝ} (hν : 0<ν) (t : ℝ) :
    LeftEig pe (perMat ν n M t) fun β => Complex.exp (Complex.I*lam (n:=n) (M:=M) ν β*t) := by
  intro β s
  have hJ := leftEig_of_skew (perGen_tr (n:=n) (M:=M) hν) (perGen_eig (n:=n) (M:=M) hν) β
  set c := Complex.I*lam (n:=n) (M:=M) ν β
  let g : ℝ → ℂ := fun t => ∑ x,conj (pe β x)*(perMat ν n M t x s:ℂ)
  have dg : ∀ t,HasDerivAt g (c*g t) t := by
    intro t
    have h : HasDerivAt g (∑ x,conj (pe β x)*((∑ w,perGen ν n M x w*perMat ν n M t w s : ℝ):ℂ)) t :=
      HasDerivAt.fun_sum fun x _ => ((perMat_deriv ν t x s).ofReal_comp).const_mul _
    convert h using 1
    push_cast
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ w,∑ x,conj (pe β x)*((perGen ν n M x w:ℂ)*(perMat ν n M t w s:ℂ))=
        (∑ x,conj (pe β x)*(perGen ν n M x w:ℂ))*(perMat ν n M t w s:ℂ) := by
      intro w; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    simp only [this,hJ,g,mul_sum]
    exact sum_congr rfl fun w _ => by ring
  let h : ℝ → ℂ := fun t => Complex.exp (-(c*t))*g t
  have dh : ∀ t,HasDerivAt h 0 t := by
    intro t
    have e1 : HasDerivAt (fun t : ℝ => Complex.exp (-(c*t))) (Complex.exp (-(c*t))*(-c)) t := by
      have := ((hasDerivAt_id (t:ℂ)).const_mul c).neg.cexp
      have := this.comp_ofReal
      simpa using this
    convert e1.mul (dg t) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (dh t).differentiableAt) (fun t => (dh t).deriv) t 0
  have g0 : g 0=conj (pe β s) := by
    simp only [g]
    rw [Finset.sum_eq_single s (fun x _ hx => by rw [perMat_zero,if_neg hx]; simp) (by simp),perMat_zero,if_pos rfl]
    simp
  simp only [h,g0,Complex.ofReal_zero,mul_zero,neg_zero,Complex.exp_zero,one_mul] at hc
  have : g t=Complex.exp (c*t)*(Complex.exp (-(c*t))*g t) := by
    rw [← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  change g t=_
  rw [this,hc]

/-- The phase of a transverse translation. -/
def zPhase (z : ℤ × ℤ) (β : SlabGrid n M × Bool) : ℂ :=
  conj (slabChar β.1 ((0 : Fin (n+1)),((((-z).1 : ℤ) : ZMod M),(((-z).2 : ℤ) : ZMod M))))

theorem shift_inv (z : ℤ × ℤ) (s : J) : shiftCoord (n:=n) (M:=M) z (shiftCoord (-z) s)=s :=
  (shiftEquiv (n:=n) (M:=M) z).right_inv s

theorem tShift_left (z : ℤ × ℤ) : LeftEig pe (tShift (n:=n) (M:=M) z) (zPhase z) := by
  intro β s
  have e1 : ∑ x,conj (pe β x)*((tShift (n:=n) (M:=M) z x s:ℝ):ℂ)=conj (pe β (shiftCoord (-z) s)) := by
    have : ∀ x,conj (pe β x)*((tShift (n:=n) (M:=M) z x s:ℝ):ℂ)=if shiftCoord (-z) s=x then conj (pe β x) else 0 := by
      intro x
      unfold tShift
      by_cases hx : s=shiftCoord z x
      · have : shiftCoord (-z) s=x := by rw [hx]; exact (shiftEquiv (n:=n) (M:=M) z).left_inv x
        rw [if_pos hx,if_pos this]; simp
      · have : shiftCoord (-z) s≠x := fun h => hx (by rw [← h,shift_inv])
        rw [if_neg hx,if_neg this]; simp
    simp only [this,sum_ite_eq,mem_univ,if_true]
  rw [e1]
  have hs : ∀ (y : I) (w : Face M),((y.1,y.2+w) : I)=y+((0 : Fin (n+1)),w) := by
    intro y w; ext <;> simp
  rcases s with y|y <;>
    simp only [shiftCoord,Sum.map_inl,Sum.map_inr,pe,Sum.elim_inl,Sum.elim_inr,hs,slab_char_add,map_mul,zPhase] <;> ring

/-! ### The truncated symbol and `D_T` -/

/-- The wave vector of a grid point. -/
def gwv (k : SlabGrid n M) : SlabWave := (gridAngle k.1,gridAngle k.2.1,gridAngle k.2.2)

/-- The symbol `d^T` on the eigenbasis. -/
def dsym (ν T : ℝ) (β : SlabGrid n M × Bool) : ℂ := dT ν T (gwv β.1) β.2

/-- The complex polarization-diagonal multiplier with symbol `d^T`. -/
def Kmat (ν T : ℝ) : Matrix J J ℂ := fun x y => ∑ β,dsym (n:=n) (M:=M) ν T β*pe β x*conj (pe β y)

/-- **`D_T`**, the polarization-diagonal multiplier with symbol `d_s^T(k)` (real by `Kmat_real`). -/
def DT (ν T : ℝ) : Matrix J J ℝ := fun x y => (Kmat (n:=n) (M:=M) ν T x y).re

/-- The reflection `(k,s)↦(-k,-s)`. -/
def flipB : SlabGrid n M × Bool ≃ SlabGrid n M × Bool where
  toFun β := (-β.1,!β.2)
  invFun β := (-β.1,!β.2)
  left_inv β := by simp
  right_inv β := by simp

theorem polar_conj (s a : Bool) : conj (energyPolar s a)=energyPolar (!s) a := by
  cases s <;> cases a <;> simp [energyPolar]

theorem pe_conj (β : SlabGrid n M × Bool) (x : J) : conj (pe β x)=pe (flipB β) x := by
  have hv : conj (vc n M)=vc n M := by simp [vc]
  rcases x with x|x <;>
    simp only [pe,flipB,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,map_mul,hv,slab_char_conj,
      bare_char_reverse,polar_conj]

theorem wv_neg (k : SlabGrid n M) : gwv (-k)=refl1 (refl2 (refl3 (gwv k))) := by
  simp only [gwv,Prod.fst_neg,Prod.snd_neg,bare_grid_angle_neg,refl1,refl2,refl3]
  rfl

theorem dsym_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) :
    dsym (n:=n) (M:=M) ν T (flipB β)=conj (dsym ν T β) := by
  simp only [dsym,flipB,Equiv.coe_fn_mk,wv_neg,dT_refl1 hν,dT_refl2 hν,dT_refl3 hν,dT_conj hν]

theorem Kmat_real {ν : ℝ} (hν : 0<ν) (T : ℝ) (x y : J) :
    ((DT (n:=n) (M:=M) ν T x y:ℝ):ℂ)=Kmat ν T x y := by
  have : conj (Kmat (n:=n) (M:=M) ν T x y)=Kmat ν T x y := by
    unfold Kmat
    rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
    refine sum_congr rfl fun β _ => ?_
    have h2 : pe (flipB (flipB β)) y=pe β y := by simp [flipB]
    rw [dsym_flip hν,← pe_conj,← pe_conj,Complex.conj_conj]
    simp only [map_mul,Complex.conj_conj]
  exact Complex.conj_eq_iff_re.mp this

theorem DT_left {ν : ℝ} (hν : 0<ν) (T : ℝ) : LeftEig pe (DT (n:=n) (M:=M) ν T) (dsym ν T) := by
  intro β s
  simp only [Kmat_real hν,Kmat,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(dsym (n:=n) (M:=M) ν T β'*pe β' x*conj (pe β' s))=
      dsym ν T β'*conj (pe β' s)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

/-! ### Coefficients of the periodic (gr-P), of `(D_T)_{[j]}` and of `𝖩_j` -/

/-- The total signed frequency `Λ_α=∑_ls_lΩ(α_l)`. -/
def tLam (ν : ℝ) {j : ℕ} (α : Fin j → SlabGrid n M × Bool) : ℝ := ∑ l,lam ν (α l)

theorem termMatPer_left {ν : ℝ} (hν : 0<ν) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) :
    LeftEig pe (termMatPer (n:=n) (M:=M) ν H τ z i l) fun β =>
      if l=i then zPhase z β*Complex.exp (Complex.I*lam (n:=n) (M:=M) ν β*(H+τ:ℝ))
      else Complex.exp (Complex.I*lam (n:=n) (M:=M) ν β*H) := by
  by_cases h : l=i
  · simp only [termMatPer,h,if_true]
    exact leftEig_mul (tShift_left z) (perMat_left hν _)
  · simp only [termMatPer,h,if_false]
    exact perMat_left hν H

theorem tcoef_termOpPer {ν : ℝ} (hν : 0<ν) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i : Fin j) (Z : Ten J j)
    (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (termOpPer (n:=n) (M:=M) ν H τ z i Z) α=
      zPhase z (α i)*Complex.exp (Complex.I*lam ν (α i)*τ)*Complex.exp (Complex.I*tLam ν α*H)*tcoef pe Z α := by
  unfold termOpPer
  rw [tcoef_list _ _ (fun l => termMatPer_left hν H τ z i l) Z α,← Fin.prod_univ_def]
  congr 1
  have e : ∀ l : Fin j,(if l=i then zPhase z (α l)*Complex.exp (Complex.I*lam (n:=n) (M:=M) ν (α l)*(H+τ:ℝ))
      else Complex.exp (Complex.I*lam (n:=n) (M:=M) ν (α l)*H))=
      (if l=i then zPhase z (α i)*Complex.exp (Complex.I*lam (n:=n) (M:=M) ν (α i)*τ) else 1)*
        Complex.exp (Complex.I*lam (n:=n) (M:=M) ν (α l)*H) := by
    intro l
    by_cases h : l=i
    · subst h; simp only [if_true]; push_cast
      rw [mul_add,Complex.exp_add]; ring
    · simp [h]
  simp only [e]
  rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_univ _),← Complex.exp_sum,tLam]
  push_cast
  rw [← sum_mul,← mul_sum]

/-- The expansion of le:gr-fourier on the eigenbasis. -/
def gsym {ι : Type*} [Fintype ι] (ν : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (β : SlabGrid n M × Bool) : ℂ :=
  ∑ i,(a i:ℂ)*(zPhase (z i) β*Complex.exp (Complex.I*lam ν β*τ i))

theorem tcoef_grPper {ν : ℝ} (hν : 0<ν) {ι : Type*} [Fintype ι] (H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {j : ℕ} (Z : Ten J j) (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (grPper (n:=n) (M:=M) ν H a τ z j Z) α=
      Complex.exp (Complex.I*tLam ν α*H)*(∑ i,gsym ν a τ z (α i))*tcoef pe Z α := by
  unfold grPper
  rw [ContinuousLinearMap.sum_apply,tcoef_sum]
  simp only [ContinuousLinearMap.sum_apply,tcoef_sum,ContinuousLinearMap.smul_apply,tcoef_smul,
    tcoef_termOpPer hν,gsym,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ν' _ => by ring

theorem tcoef_DT {ν : ℝ} (hν : 0<ν) (T : ℝ) {j : ℕ} (Z : Ten J j) (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (cSum (DT (n:=n) (M:=M) ν T) Z) α=(∑ i,dsym ν T (α i))*tcoef pe Z α := by
  rw [cSum,ContinuousLinearMap.sum_apply,tcoef_sum]
  simp only [tcoef_left (DT_left hν T),sum_mul]

theorem tcoef_J {ν : ℝ} (hν : 0<ν) {j : ℕ} (Z : Ten J j) (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (cSum (perGen ν n M) Z) α=(Complex.I*tLam ν α)*tcoef pe Z α := by
  rw [tcoef_cSum _ (perGen_tr hν) (lam ν) (perGen_eig hν),tLam]

/-! ### The expansion against `d^T` -/

theorem zPhase_eq (z : ℤ × ℤ) (β : SlabGrid n M × Bool) :
    zPhase z β=fourier (-z.1) (gwv β.1).2.1*fourier (-z.2) (gwv β.1).2.2 := by
  have h1 := grid_character β.1.2.1 (-z.1)
  have h2 := grid_character β.1.2.2 (-z.2)
  simp only [zPhase,slabChar,faceCharacter,map_zero,mul_zero,neg_zero,AddChar.map_zero_eq_one,
    one_mul,Prod.fst_neg,Prod.snd_neg,gwv]
  rw [← h1,← h2,← AddChar.map_add_eq_mul]
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,Complex.conj_conj]

theorem gsym_approx {ν : ℝ} (T : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    (β : SlabGrid n M × Bool) : ‖gsym ν a τ z β-dsym ν T β‖ ≤ T^(-2:ℝ) := by
  obtain ⟨ρ1,h1⟩ := hρ1
  obtain ⟨ρ2,h2⟩ := hρ2
  set k := gwv β.1
  set F : ι → ℂ := fun i => (a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign β.2*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)
  have hg : gsym ν a τ z β=∑ i,F i := by
    have s1 : gsym ν a τ z β=∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign β.2*om ν k)))*
        (fourier (-(z i).1) k.2.1*fourier (-(z i).2) k.2.2) := by
      unfold gsym
      refine sum_congr rfl fun i _ => ?_
      rw [zPhase_eq]
      have : lam (n:=n) (M:=M) ν β=waveSign β.2*om ν k := rfl
      rw [this]; push_cast
      rw [show Complex.I*((waveSign β.2:ℂ)*(om ν k:ℂ))*(τ i:ℂ)=Complex.I*((τ i:ℂ)*((waveSign β.2:ℂ)*(om ν k:ℂ))) by ring]
      ring
    rw [s1,← ρ2.sum_comp,← ρ1.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨a2,t2,z2⟩ := h2 (ρ1 i)
    obtain ⟨a1,t1,z1⟩ := h1 i
    simp only [F,a2,t2,z2,a1,t1,z1,neg_neg]
  rw [hg,norm_sub_rev]
  exact happ β.2 k

/-! ### The periodic bound -/

theorem sum_sq_bound {α : Type*} [Fintype α] (u v w : α → ℝ) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hu : ∀ x,0 ≤ u x) (hv : ∀ x,0 ≤ v x) (hw : ∀ x,0 ≤ w x) (h : ∀ x,w x ≤ A*u x+b*v x) :
    ∑ x,w x^2 ≤ (A*Real.sqrt (∑ x,u x^2)+b*Real.sqrt (∑ x,v x^2))^2 := by
  have su : 0 ≤ ∑ x,u x^2 := sum_nonneg fun x _ => sq_nonneg _
  have sv : 0 ≤ ∑ x,v x^2 := sum_nonneg fun x _ => sq_nonneg _
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ u v
  have e1 : ∑ x,w x^2 ≤ ∑ x,(A*u x+b*v x)^2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (hw x) (h x) 2
  have e2 : ∑ x,(A*u x+b*v x)^2=A^2*∑ x,u x^2+2*A*b*∑ x,u x*v x+b^2*∑ x,v x^2 := by
    simp only [add_sq,sum_add_distrib,mul_sum]; congr 1; congr 1
    · exact sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun x _ => by ring
  have q1 := Real.sq_sqrt su
  have q2 := Real.sq_sqrt sv
  have hAb : 0 ≤ 2*A*b := by positivity
  have := mul_le_mul_of_nonneg_left cs hAb
  nlinarith [Real.sqrt_nonneg (∑ x,u x^2),Real.sqrt_nonneg (∑ x,v x^2)]

/-- **le:gr-shift, periodic part**: for a family with the conclusions of le:gr-fourier,
`‖𝒫_j^{per}Z-(D_T)_{[j]}Z‖≤j(B+T^{-2})H‖𝖩_jZ‖+jT^{-2}‖Z‖` for any bound `B` of `d^T`. -/
theorem grPper_DT {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    {Bd : ℝ} (hBd : ∀ k s,‖dT ν T k s‖ ≤ Bd)
    {H : ℝ} (hH : 0 ≤ H) {j : ℕ} (Z : Ten J j) :
    ‖grPper (n:=n) (M:=M) ν H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
      j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+j*T^(-2:ℝ)*‖Z‖ := by
  set ε := T^(-2:ℝ)
  have hε : 0 ≤ ε := by positivity
  have hB : 0 ≤ Bd := (norm_nonneg _).trans (hBd (0,0,0) true)
  set c := fun α : Fin j → SlabGrid n M × Bool => tcoef pe Z α
  set G := fun α : Fin j → SlabGrid n M × Bool => ∑ i,gsym ν a τ z (α i)
  set D := fun α : Fin j → SlabGrid n M × Bool => ∑ i,dsym (n:=n) (M:=M) ν T (α i)
  set X := grPper (n:=n) (M:=M) ν H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z
  have cX : ∀ α,tcoef pe X α=(Complex.exp (Complex.I*tLam ν α*H)*G α-D α)*c α := by
    intro α
    rw [tcoef_sub,tcoef_grPper hν,tcoef_DT hν]; ring
  have gd := fun β => gsym_approx (n:=n) (M:=M) T a τ z happ hρ1 hρ2 β
  have hG : ∀ α,‖G α‖ ≤ j*(Bd+ε) := by
    intro α
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i,‖gsym ν a τ z (α i)‖ ≤ Bd+ε := fun i => by
      have h1 := hBd (gwv (α i).1) (α i).2
      have h2 := norm_sub_norm_le (gsym ν a τ z (α i)) (dsym (n:=n) (M:=M) ν T (α i))
      have h3 := gd (α i)
      unfold dsym at h2 h3; linarith
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hGD : ∀ α,‖G α-D α‖ ≤ j*ε := by
    intro α
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => gd (α i)).trans (le_of_eq ?_))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : ∀ α,‖Complex.exp (Complex.I*tLam ν α*H)*G α-D α‖ ≤
      j*(Bd+ε)*H*abs (tLam ν α)+j*ε := by
    intro α
    have e : Complex.exp (Complex.I*tLam ν α*H)*G α-D α=
        (Complex.exp (Complex.I*((tLam ν α*H:ℝ):ℂ))-1)*G α+(G α-D α) := by push_cast; ring_nf
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=tLam (n:=n) (M:=M) ν α*H)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hH] at h1
    have := mul_le_mul h1 (hG α) (norm_nonneg _) (by positivity)
    have := hGD α
    nlinarith [abs_nonneg (tLam (n:=n) (M:=M) ν α)]
  have pX := tparseval pe_orth pe_compl X
  have pZ := tparseval pe_orth pe_compl Z
  have pJ := tparseval pe_orth pe_compl (cSum (perGen ν n M) Z)
  simp only [cX,tcoef_J hν,norm_mul] at pX pJ
  simp only [Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at pJ
  have key := sum_sq_bound (fun α => abs (tLam (n:=n) (M:=M) ν α)*‖c α‖) (fun α => ‖c α‖)
    (fun α => ‖Complex.exp (Complex.I*tLam ν α*H)*G α-D α‖*‖c α‖)
    (A:=j*(Bd+ε)*H) (b:=j*ε) (by positivity) (by positivity) (fun α => by positivity)
    (fun α => norm_nonneg _) (fun α => by positivity) (fun α => by
      have := mul_le_mul_of_nonneg_right (hm α) (norm_nonneg (c α))
      nlinarith [norm_nonneg (c α)])
  have s1 : Real.sqrt (∑ α,(abs (tLam (n:=n) (M:=M) ν α)*‖c α‖)^2)=‖cSum (perGen ν n M) Z‖ := by
    rw [show (∑ α,(abs (tLam (n:=n) (M:=M) ν α)*‖c α‖)^2)=‖cSum (perGen ν n M) Z‖^2 by
      rw [pJ]]
    exact Real.sqrt_sq (norm_nonneg _)
  have s2 : Real.sqrt (∑ α,‖c α‖^2)=‖Z‖ := by rw [← pZ]; exact Real.sqrt_sq (norm_nonneg _)
  rw [s1,s2] at key
  have : ‖X‖^2 ≤ (j*(Bd+ε)*H*‖cSum (perGen ν n M) Z‖+j*ε*‖Z‖)^2 := by
    rw [pX]; refine le_trans (le_of_eq (sum_congr rfl fun α _ => by ring)) key
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this

/-- **le:gr-shift, second bound** (before the choice of `R`, `H`, `T`): for a family with the
conclusions of le:gr-fourier and `|τ|≤H`,
`‖𝒫_jZ-(D_T)_{[j]}Z‖≤j(∑|a|)j[(3ε/(2ν³)+Qe^{2κH-τR})2H‖Z‖+2(2R+2)m]
  +j(B_T+T^{-2})H‖𝖩_jZ‖+jT^{-2}‖Z‖`, `m=sup_{i,l}‖E_{i,l}Z‖`. -/
theorem gr_shift_second {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {T : ℝ},0 ≤ T → ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τ i| ≤ H) →
      ∀ (R j : ℕ) (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ m) →
      ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
        j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*‖Z‖+2*(2*R+2)*m))+
          (j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+j*T^(-2:ℝ)*‖Z‖) := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,hc⟩ := grP_per_compare hν
  refine ⟨κ,τ₀,Q,hκ,hτ₀,hQ,?_⟩
  intro n M _ ε hε hs T hT ι _ a τ z happ hρ1 hρ2 Bd hBd H hH hτ R j Z m hm
  have h1 := hc n M hε hs a τ z hH hτ R j Z hm
  have h2 := grPper_DT (n:=n) (M:=M) hν hT a τ z happ hρ1 hρ2 hBd hH Z
  have := norm_sub_le_norm_sub_add_norm_sub
    (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z) (grPper (n:=n) (M:=M) ν H a τ z j Z)
    (cSum (DT (n:=n) (M:=M) ν T) Z)
  linarith

/-! ### `d^T` is bounded uniformly in `T`, and so is `D_T` -/

/-- **`d_s^T` is bounded uniformly in `T`** (growing.tex: "It is bounded uniformly in `T`"):
`|h_t|≤C(1+t)^{-7/6}` is integrable. -/
theorem dT_uniform {ν : ℝ} (hν : 0<ν) : ∃ Bd : ℝ,0 ≤ Bd ∧ ∀ T : ℝ,0 ≤ T → ∀ k s,‖dT ν T k s‖ ≤ Bd := by
  obtain ⟨D,hD,hd⟩ := h_decay205 hν
  refine ⟨3*(1/ν^2)^3/ν+3*(6*D),by positivity,fun T hT k s => ?_⟩
  unfold dT
  have a := omega_ge hν k
  have a0 : 0<om ν k := hν.trans_le a
  have hs : ‖(waveSign s:ℂ)‖=1 := by cases s <;> simp [waveSign]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_mul,norm_mul,norm_mul,hs,Complex.norm_I,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos a0]
    have hb := h_bound hν 0 k
    have : ‖(3:ℂ)‖=3 := by simp
    rw [this,div_le_div_iff₀ a0 hν]
    have : ‖h205 ν 0 k‖*ν ≤ (1/ν^2)^3*om ν k := by
      calc ‖h205 ν 0 k‖*ν ≤ (1/ν^2)^3*ν := mul_le_mul_of_nonneg_right hb hν.le
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
    nlinarith
  · rw [norm_mul]
    have : ‖(3:ℂ)‖=3 := by simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpt : ∀ᵐ t,t ∈ Set.Ioc 0 T → ‖h205 ν t k*Complex.exp (lineRate (om ν k) s*t)‖ ≤ D*(1+t)^(-(7:ℝ)/6) := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hu : ‖Complex.exp (lineRate (om ν k) s*t)‖=1 := by
        have : lineRate (om ν k) s*t=Complex.I*((-(waveSign s*om ν k*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
        rw [this,Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul,hu,mul_one]; exact hd t ht.1.le k
    have ci : IntervalIntegrable (fun t : ℝ => D*(1+t)^(-(7:ℝ)/6)) MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx => ?_)
      left
      rw [Set.uIcc_of_le hT] at hx
      have := hx.1; show (1:ℝ)+x≠0; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le hT hpt ci).trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-(7:ℝ)/6)) 1,add_zero,
      integral_rpow (Or.inr ⟨by norm_num,by rw [Set.uIcc_of_le (by linarith)]; simp⟩)]
    have q0 : 0 ≤ (1+T)^(-(7:ℝ)/6+1) := Real.rpow_nonneg (by linarith) _
    rw [Real.one_rpow]
    have : ((1+T)^(-(7:ℝ)/6+1)-1)/(-(7:ℝ)/6+1)=6*(1-(1+T)^(-(7:ℝ)/6+1)) := by
      rw [show -(7:ℝ)/6+1=-(1/6) by norm_num]; field_simp; ring
    rw [this]
    nlinarith

/-- **`D_T` is bounded**: `‖(D_T)_{[j]}Z‖≤jB‖Z‖`. -/
theorem DT_norm {ν : ℝ} (hν : 0<ν) {T Bd : ℝ} (hBd : ∀ k s,‖dT ν T k s‖ ≤ Bd) {j : ℕ} (Z : Ten J j) :
    ‖cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤ j*Bd*‖Z‖ := by
  have hB : 0 ≤ Bd := (norm_nonneg _).trans (hBd (0,0,0) true)
  have p1 := tparseval pe_orth pe_compl (cSum (DT (n:=n) (M:=M) ν T) Z)
  have p2 := tparseval pe_orth pe_compl Z
  simp only [tcoef_DT hν,norm_mul] at p1
  have hD : ∀ α : Fin j → SlabGrid n M × Bool,‖∑ i,dsym (n:=n) (M:=M) ν T (α i)‖ ≤ j*Bd := by
    intro α
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hBd (gwv (α i).1) (α i).2).trans (le_of_eq ?_))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : ‖cSum (DT (n:=n) (M:=M) ν T) Z‖^2 ≤ (j*Bd*‖Z‖)^2 := by
    rw [p1,mul_pow,p2,mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD α) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this

end

end SlabHeat3D
