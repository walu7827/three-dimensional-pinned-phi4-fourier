import SlabHeat3D.M4FreeModes
import SlabHeat3D.M4AngleCount
import SlabHeat3D.M4LayerTensor

/-!
# M4: le:gr-layer, the third bound on the slab

growing.tex, le:gr-layer: "`sup_{i,l}‖E_{i,l}Z‖≤n^{-1/32+o(1)}`", where `E_{i,l}`
"keep[s] only that layer on leg `i`". Proof: "Decompose `C_j^0` into free-end
cosines, transverse Fourier modes and polarizations. The part where the total
signed frequency exceeds `n^{-1/8}` has norm at most `n^{-1/8+o(1)}`. Fix all
spectral indices of the other legs and the transverse wave number and sign of
leg `i`. The remaining normal angles … at most `C(1+n^{1-1/16})` of them, and each
normalized cosine is at most `√(2/(n+1))` on the given layer. Cauchy–Schwarz over
these normal indices and orthogonality in the unrestricted ones give the third
bound."

The one-leg eigenbasis of `C^{0T}=((0,-U_0),(U_0,0))` is
`e_{h,k,±}=(v_{h,k},±iv_{h,k})/√2` with eigenvalue `∓i√λ_{h,k}` (`legMode_eig`).
`gr_layer_third`: for every `δ>0`,
`‖E_{i,l}Z‖²≤2(⌊(n+1)√(δW)⌋+1)·\frac{2}{n+1}‖Z‖²+2δ^{-2}‖C_j^0Z‖²`, `W=√(ν²+12)`.
With `δ=n^{-1/8}` and the second bound this is the paper's `n^{-1/16+o(1)}` for
`‖E_{i,l}Z‖²`.
-/

namespace SlabHeat3D.EulerSum
open Matrix Finset ProdBasis Tensor
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The sign of a polarization. -/
def legSign (b : Bool) : ℝ := if b then 1 else -1

theorem legSign_sq (b : Bool) : legSign b^2=1 := by cases b <;> simp [legSign]

/-- The one-leg modes `e_{h,k,b}`. -/
def legMode (β : Fin (n+1) × Face M × Bool) : J → ℂ :=
  Sum.elim (fun x => siteMode β.1 β.2.1 x/(Real.sqrt 2:ℂ))
    (fun x => (legSign β.2.2:ℂ)*Complex.I*siteMode β.1 β.2.1 x/(Real.sqrt 2:ℂ))

/-- Their eigenvalues `-b√λ_{h,k}`. -/
def legLam (ν : ℝ) (β : Fin (n+1) × Face M × Bool) : ℝ := -legSign β.2.2*Real.sqrt (bareEig n ν β.1 β.2.1)

theorem sqrt2_sq : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num

theorem legMode_orth : Orth (legMode (n:=n) (M:=M)) := by
  intro β β'
  rw [Fintype.sum_sum_type]
  simp only [legMode,Sum.elim_inl,Sum.elim_inr,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have ho := siteMode_orth β.1 β'.1 β.2.1 β'.2.1
  have h2 : (Real.sqrt 2:ℂ) ≠ 0 := by
    have : (0:ℝ)<Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have e : ∑ x,conj (siteMode β.1 β.2.1 x)/(Real.sqrt 2:ℂ)*(siteMode β'.1 β'.2.1 x/(Real.sqrt 2:ℂ))+
      ∑ x,(legSign β.2.2:ℂ)*(-Complex.I)*conj (siteMode β.1 β.2.1 x)/(Real.sqrt 2:ℂ)*
        ((legSign β'.2.2:ℂ)*Complex.I*siteMode β'.1 β'.2.1 x/(Real.sqrt 2:ℂ))=
      (1+(legSign β.2.2:ℂ)*(legSign β'.2.2:ℂ))/2*∑ x,conj (siteMode β.1 β.2.1 x)*siteMode β'.1 β'.2.1 x := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    field_simp
    rw [show (Real.sqrt 2:ℂ)^2=2 by rw [sq,sqrt2_sq]]
    ring_nf; rw [Complex.I_sq]; ring
  rw [e,ho]
  obtain ⟨h,k,b⟩ := β
  obtain ⟨h',k',b'⟩ := β'
  by_cases hh : (h,k)=(h',k')
  · rw [if_pos hh]
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl⟩ := hh
    cases b <;> cases b' <;> simp [legSign] <;> norm_num
  · rw [if_neg hh,mul_zero,if_neg]
    intro e'; apply hh; simp only [Prod.mk.injEq] at e' ⊢; exact ⟨e'.1,e'.2.1⟩

theorem card_legModes : Fintype.card (Fin (n+1) × Face M × Bool)=Fintype.card J := by
  simp [Fintype.card_sum,Fintype.card_prod]; ring

/-- **The eigen-equation**: `C^{0T}e_β=iλ_βe_β`. -/
theorem legMode_eig (hν : 0<ν) (β : Fin (n+1) × Face M × Bool) (z : J) :
    ∑ y,(((freeDrift (freeRoot n M hν))ᵀ z y : ℝ):ℂ)*legMode β y=(Complex.I*legLam ν β)*legMode β z := by
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hR := root_mode (n:=n) (M:=M) hν β.1 β.2.1
  have hU : ∀ x y,freeRoot n M hν y x=freeRoot n M hν x y := fun x y => by
    rw [← transpose_apply (freeRoot n M hν) x y]; unfold freeRoot; rw [hu]
  have hp := legSign_sq β.2.2
  have h2 : (Real.sqrt 2:ℂ) ≠ 0 := by
    have : (0:ℝ)<Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  rw [Fintype.sum_sum_type]
  cases z with
  | inl x =>
    simp only [freeDrift,transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,
      Complex.ofReal_zero,zero_mul,sum_const_zero,zero_add,legMode,Sum.elim_inl,Sum.elim_inr,
      Matrix.neg_apply,hU,Complex.ofReal_neg,legLam]
    have : ∑ y,-(freeRoot n M hν x y:ℂ)*((legSign β.2.2:ℂ)*Complex.I*siteMode β.1 β.2.1 y/(Real.sqrt 2:ℂ))=
        -((legSign β.2.2:ℂ)*Complex.I/(Real.sqrt 2:ℂ))*∑ y,(freeRoot n M hν x y:ℂ)*siteMode β.1 β.2.1 y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this,hR x]
    push_cast; ring
  | inr x =>
    simp only [freeDrift,transpose_apply,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
      Complex.ofReal_zero,zero_mul,sum_const_zero,add_zero,legMode,Sum.elim_inl,Sum.elim_inr,hU,legLam]
    have : ∑ y,(freeRoot n M hν x y:ℂ)*(siteMode β.1 β.2.1 y/(Real.sqrt 2:ℂ))=
        (1/(Real.sqrt 2:ℂ))*∑ y,(freeRoot n M hν x y:ℂ)*siteMode β.1 β.2.1 y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this,hR x]
    have hpC : (legSign β.2.2:ℂ)^2=1 := by exact_mod_cast hp
    push_cast
    linear_combination (-(Real.sqrt (bareEig n ν β.1 β.2.1):ℂ)*siteMode β.1 β.2.1 x/(Real.sqrt 2:ℂ))*hpC+
      ((legSign β.2.2:ℂ)^2*(Real.sqrt (bareEig n ν β.1 β.2.1):ℂ)*siteMode β.1 β.2.1 x/(Real.sqrt 2:ℂ))*Complex.I_sq

/-- The layer `l` of a leg (both components). -/
def layerSet (l : Fin (n+1)) : Finset J := univ.filter fun z => (Sum.elim id id z : I).1=l

theorem layerSet_sum {R : Type*} [AddCommMonoid R] (l : Fin (n+1)) (f : J → R) :
    ∑ z ∈ layerSet (M:=M) l,f z=∑ x : Face M,(f (Sum.inl (l,x))+f (Sum.inr (l,x))) := by
  unfold layerSet
  rw [sum_filter,Fintype.sum_sum_type,← sum_add_distrib,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,id]
  rw [sum_eq_single l]
  · simp [sum_add_distrib]
  · intro b _ hb; simp [hb]
  · simp

theorem freeDriftT_skew (hν : 0<ν) :
    ((freeDrift (freeRoot n M hν))ᵀ).transpose=-(freeDrift (freeRoot n M hν))ᵀ := by
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hu' : (freeRoot n M hν)ᵀ=freeRoot n M hν := by unfold freeRoot; exact hu
  rw [transpose_transpose]
  unfold freeDrift
  rw [fromBlocks_transpose,fromBlocks_neg]
  simp [hu']

/-- **The third bound of le:gr-layer on the slab**: with `W=√(ν²+12)`, for every
`δ>0` the layer-`l` mass of leg `i` is at most
`2(⌊(n+1)√(δW)⌋+1)·\frac{2}{n+1}‖Z‖²+2δ^{-2}‖C_j^0Z‖²`. -/
theorem gr_layer_third (hν : 0<ν) {δ : ℝ} (hδ : 0<δ) {j : ℕ} (i : Fin j) (l : Fin (n+1))
    (Z : Ten J j) :
    ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ layerSet (M:=M) l),Z.ofLp t^2 ≤
      2*((⌊((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))⌋₊+1:ℕ):ℝ)*(2/((n:ℝ)+1))*‖Z‖^2+
        2/δ^2*‖cSum (freeDrift (freeRoot n M hν))ᵀ Z‖^2 := by
  have h2 : (Real.sqrt 2:ℂ) ≠ 0 := by
    have : (0:ℝ)<Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  refine layer_mass_bound legMode_orth (compl_of_orth legMode_orth card_legModes) (layerSet l)
    (fun β => (β.2.1,β.2.2)) ?_ ?_ _ (freeDriftT_skew hν) (legLam ν) (legMode_eig hν) hδ ?_ i Z
  · -- different transverse number or sign: orthogonal on the layer
    rintro ⟨h,k,b⟩ ⟨h',k',b'⟩ hne
    rw [layerSet_sum]
    simp only [legMode,Sum.elim_inl,Sum.elim_inr,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I]
    have e : ∀ x : Face M,conj (siteMode h k (l,x))/(Real.sqrt 2:ℂ)*(siteMode h' k' (l,x)/(Real.sqrt 2:ℂ))+
        (legSign b:ℂ)*(-Complex.I)*conj (siteMode h k (l,x))/(Real.sqrt 2:ℂ)*
          ((legSign b':ℂ)*Complex.I*siteMode h' k' (l,x)/(Real.sqrt 2:ℂ))=
        (1+(legSign b:ℂ)*(legSign b':ℂ))/2*((CosBasis.cosB (n+1) h l:ℂ)*(CosBasis.cosB (n+1) h' l:ℂ)/(M:ℂ)^2)*
          (star (modeChar k x)*modeChar k' x) := by
      intro x
      have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
      simp only [siteMode,map_div₀,map_mul,Complex.conj_ofReal,map_natCast]
      rw [show star (modeChar k x)=conj (modeChar k x) from rfl]
      field_simp
      rw [show (Real.sqrt 2:ℂ)^2=2 by rw [sq,sqrt2_sq]]
      ring_nf; rw [Complex.I_sq]; ring
    simp only [e]
    rw [← mul_sum,char_orth]
    by_cases hk : k'=k
    · subst hk
      have hb : b ≠ b' := fun hb => hne (by rw [hb])
      cases b <;> cases b' <;> simp_all [legSign]
    · rw [if_neg hk,mul_zero]
  · -- layer mass of a mode
    rintro ⟨h,k,b⟩
    rw [layerSet_sum]
    have e : ∀ x : Face M,‖legMode (h,k,b) (Sum.inl (l,x))‖^2+‖legMode (h,k,b) (Sum.inr (l,x))‖^2=
        ‖siteMode h k (l,x)‖^2 := by
      intro x
      have hp : |legSign b|=1 := by cases b <;> simp [legSign]
      simp only [legMode,Sum.elim_inl,Sum.elim_inr,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,hp,one_mul,mul_one,abs_of_pos (Real.sqrt_pos.mpr two_pos)]
      rw [div_pow,Real.sq_sqrt (by norm_num)]; ring
    simp only [e]
    exact siteMode_layer h k l
  · -- counting the normal angles
    rintro ⟨k,b⟩ μ
    set W := Real.sqrt (ν^2+12)
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have hτ := transEig_range k
    have hc := CosBasis.angle_count (N:=n+1) (by omega) (c:=ν^2+transEig k+2) (ν:=ν) (W:=W) (δ:=δ) (μ:=μ)
      (σ:=-legSign b) hν (by linarith) (by rw [Real.sq_sqrt (by positivity)]; linarith) hW0 hδ.le
      (by rw [neg_sq,legSign_sq])
    have hinj : (univ.filter fun β : Fin (n+1) × Face M × Bool => (β.2.1,β.2.2)=(k,b) ∧ |legLam ν β-μ| ≤ δ).card ≤
        ((range (n+1)).filter fun h => |-legSign b*Real.sqrt (ν^2+transEig k+2-2*Real.cos (CosBasis.ang (n+1) h))-μ| ≤ δ).card := by
      refine card_le_card_of_injOn (fun β => (β.1:ℕ)) ?_ ?_
      · rintro ⟨h,k',b'⟩ hβ
        simp only [coe_filter,Set.mem_setOf_eq,mem_univ,true_and,Prod.mk.injEq] at hβ
        obtain ⟨⟨rfl,rfl⟩,hl⟩ := hβ
        simp only [coe_filter,mem_range,Set.mem_setOf_eq]
        exact ⟨h.isLt,by simpa [legLam,bareEig] using hl⟩
      · rintro ⟨h,k',b'⟩ hβ ⟨h'',k'',b''⟩ hβ' hh
        simp only [coe_filter,Set.mem_setOf_eq,mem_univ,true_and,Prod.mk.injEq] at hβ hβ'
        obtain ⟨⟨rfl,rfl⟩,-⟩ := hβ
        obtain ⟨⟨rfl,rfl⟩,-⟩ := hβ'
        simp only at hh
        rw [Fin.ext hh]
    have hr : ((univ.filter fun β : Fin (n+1) × Face M × Bool => (β.2.1,β.2.2)=(k,b) ∧ |legLam ν β-μ| ≤ δ).card:ℝ)-1 ≤
        ((n:ℝ)+1)*Real.sqrt (δ*W) := by
      have := (Nat.cast_le (α:=ℝ)).mpr hinj
      push_cast at hc; linarith
    have hf := Nat.le_floor (n:=_) (a:=((n:ℝ)+1)*Real.sqrt (δ*W))
      (show (((univ.filter fun β : Fin (n+1) × Face M × Bool => (β.2.1,β.2.2)=(k,b) ∧ |legLam ν β-μ| ≤ δ).card-1:ℕ):ℝ) ≤ _ by
        rcases Nat.eq_zero_or_pos (univ.filter fun β : Fin (n+1) × Face M × Bool => (β.2.1,β.2.2)=(k,b) ∧ |legLam ν β-μ| ≤ δ).card with h0|h0
        · rw [h0]; simp; positivity
        · push_cast [Nat.one_le_iff_ne_zero.mpr h0.ne']; exact hr)
    beta_reduce
    omega

end

end SlabHeat3D.EulerSum
