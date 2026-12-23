import SlabHeat3D.M4GrLoc3

/-!
# M4, le:gr-loc, second line: the cut as diagonal multiplier plus a commutator

growing.tex le:gr-loc: "The polarization-diagonal part of the cut symbol is `D_T`. For the
off-diagonal part write, as in Lemma offdiag-leg, `[J,H_i']` on leg `i`, with divisor `±2iΩ`."

`Hm` is the real one-leg matrix with symbol `offG` from `e_{k,s}` to `e_{k,\bar s}`; the torus cut
equals `multM dc+[J,Hm]` with `dc` the polarization diagonal of `cutSym` (`cut_decomp`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem cutSym_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) (k : SlabGrid n M) (s s' : Bool) :
    cutSym ν T (-k) (!s) (!s')=conj (cutSym ν T k s s') := by
  have hw : bareFrequency ν (gridPoint 0 (-k))=bareFrequency ν (gridPoint 0 k) := by
    rw [bare_grid_reverse,reverse_frequency]
  have hc : ∀ t,conj (gridCube205 ν t k)=gridCube205 ν t k := fun t => gridCube_conj hν t k
  have he : ∀ t : ℝ,conj (Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s'*t))=
      Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) (!s')*t) := by
    intro t
    rw [← Complex.exp_conj]
    congr 1
    cases s' <;> simp [lineRate,waveSign,map_mul,Complex.conj_ofReal]
  rw [cutSym_eq hν,cutSym_eq hν,polar_ft,polar_tt,polar_ft,polar_tt,hw]
  simp only [gridCube_neg hν,map_sub,map_mul,map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal,
    map_ofNat,map_inv₀,hc]
  rw [← integral_conj]
  simp only [map_mul,hc,he]
  have w1 : (waveSign (!s'):ℂ)=-waveSign s' := by cases s' <;> simp [waveSign]
  have w2 : (waveSign (!s):ℂ)=-waveSign s := by cases s <;> simp [waveSign]
  rw [w1,w2]
  ring

theorem lam_flipB (ν : ℝ) (β : SlabGrid n M × Bool) : lam ν (flipB β)=-lam ν β := by
  have hw : bareFrequency ν (gridPoint 0 (-β.1))=bareFrequency ν (gridPoint 0 β.1) := by
    rw [bare_grid_reverse,reverse_frequency]
  simp only [lam,flipB,Equiv.coe_fn_mk,hw]
  cases β.2 <;> simp [waveSign]

theorem flip_comm (β : SlabGrid n M × Bool) : flipB (flipS β)=flipS (flipB β) := by
  simp [flipB,flipS]

theorem offG_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) :
    offG ν T (flipB β)=conj (offG ν T β) := by
  unfold offG
  rw [← flip_comm,lam_flipB,lam_flipB]
  have : (flipB β).1=-β.1 := rfl
  have h2 : (flipB β).2=!β.2 := rfl
  rw [this,h2,cutSym_flip hν,map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1; ring

/-! ### The off-diagonal matrix `H'` -/

def Hc (ν T : ℝ) : Matrix J J ℂ := fun x y => ∑ β,offG (n:=n) (M:=M) ν T β*pe β x*conj (pe (flipS β) y)

def Hm (ν T : ℝ) : Matrix J J ℝ := fun x y => (Hc (n:=n) (M:=M) ν T x y).re

theorem Hc_real {ν : ℝ} (hν : 0<ν) (T : ℝ) (x y : J) : conj (Hc (n:=n) (M:=M) ν T x y)=Hc ν T x y := by
  unfold Hc
  rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
  refine sum_congr rfl fun β _ => ?_
  rw [offG_flip hν,← pe_conj,← flip_comm,← pe_conj]
  simp only [map_mul,Complex.conj_conj]

theorem Hm_cast {ν : ℝ} (hν : 0<ν) (T : ℝ) (x y : J) : ((Hm (n:=n) (M:=M) ν T x y:ℝ):ℂ)=Hc ν T x y :=
  Complex.conj_eq_iff_re.mp (Hc_real hν T x y)

theorem Hm_act {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) (y : J) :
    ∑ x,conj (pe β x)*(Hm (n:=n) (M:=M) ν T x y:ℂ)=offG ν T β*conj (pe (flipS β) y) := by
  simp only [Hm_cast hν,Hc,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(offG ν T β'*pe β' x*conj (pe (flipS β') y))=
      offG ν T β'*conj (pe (flipS β') y)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true]

/-- Matrices are determined by their left action on the eigenbasis. -/
theorem mat_ext {A B : Matrix J J ℝ}
    (h : ∀ β y,∑ x,conj (pe β x)*(A x y:ℂ)=∑ x,conj (pe β x)*(B x y:ℂ)) : A=B := by
  have hrec : ∀ (C : Matrix J J ℝ) (x y : J),(C x y:ℂ)=∑ β,pe β x*∑ x',conj (pe β x')*(C x' y:ℂ) := by
    intro C x y
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ x',∑ β,pe β x*(conj (pe β x')*(C x' y:ℂ))=(∑ β,pe β x*conj (pe β x'))*(C x' y:ℂ) := by
      intro x'; rw [sum_mul]; exact sum_congr rfl fun β _ => by ring
    simp only [this,pe_compl x,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  ext x y
  have h1 := hrec A x y
  have h2 := hrec B x y
  simp only [h] at h1
  exact_mod_cast h1.trans h2.symm

theorem cut_act2 {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) (y : J) :
    ∑ x,conj (pe β x)*(periodicCut205 ν T x y:ℂ)=cutSym ν T β.1 β.2 β.2*conj (pe β y)+
      cutSym ν T β.1 β.2 (!β.2)*conj (pe (flipS β) y) := by
  rw [cut_act hν T β y,Fintype.sum_prod_type,
    Finset.sum_eq_single β.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true,Fintype.sum_bool,flipS]
  rcases β with ⟨k,s⟩
  cases s <;> simp only [Bool.not_false,Bool.not_true] <;> ring

/-- The polarization diagonal of the cut symbol. -/
def dc (ν T : ℝ) (β : SlabGrid n M × Bool) : ℂ := cutSym ν T β.1 β.2 β.2

theorem dc_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) :
    dc (n:=n) (M:=M) ν T (flipB β)=conj (dc ν T β) := by
  unfold dc
  exact cutSym_flip hν T β.1 β.2 β.2

/-- **The torus cut is the diagonal multiplier plus the commutator `[J,H']`.** -/
theorem cut_decomp {ν : ℝ} (hν : 0<ν) (T : ℝ) :
    periodicCut205 (n:=n) (M:=M) ν T=multM (dc ν T)+(perGen ν n M*Hm ν T-Hm ν T*perGen ν n M) := by
  have hJ := leftEig_of_skew (perGen_tr (n:=n) (M:=M) hν) (perGen_eig (n:=n) (M:=M) hν)
  have hD := multM_left (dc_flip (n:=n) (M:=M) hν T)
  refine mat_ext fun β y => ?_
  rw [cut_act2 hν]
  have e1 : ∑ x,conj (pe β x)*(((perGen ν n M*Hm (n:=n) (M:=M) ν T : Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ z,(∑ x,conj (pe β x)*(perGen ν n M x z:ℂ))*(Hm (n:=n) (M:=M) ν T z y:ℂ) := by
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  have e2 : ∑ x,conj (pe β x)*(((Hm (n:=n) (M:=M) ν T*perGen ν n M : Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ z,(∑ x,conj (pe β x)*(Hm (n:=n) (M:=M) ν T x z:ℂ))*(perGen ν n M z y:ℂ) := by
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  have e3 : ∑ z,(∑ x,conj (pe β x)*(perGen ν n M x z:ℂ))*(Hm (n:=n) (M:=M) ν T z y:ℂ)=
      Complex.I*lam ν β*(offG ν T β*conj (pe (flipS β) y)) := by
    simp only [hJ β,mul_assoc,← mul_sum,Hm_act hν]
  have e4 : ∑ z,(∑ x,conj (pe β x)*(Hm (n:=n) (M:=M) ν T x z:ℂ))*(perGen ν n M z y:ℂ)=
      offG ν T β*(Complex.I*lam ν (flipS β)*conj (pe (flipS β) y)) := by
    simp only [Hm_act hν,mul_assoc,← mul_sum,hJ (flipS β)]
  have e0 : ∑ x,conj (pe β x)*(((multM (dc (n:=n) (M:=M) ν T)+(perGen ν n M*Hm ν T-Hm ν T*perGen ν n M) : Matrix J J ℝ) x y:ℝ):ℂ)=
      ∑ x,conj (pe β x)*(multM (dc (n:=n) (M:=M) ν T) x y:ℂ)+
      (∑ x,conj (pe β x)*(((perGen ν n M*Hm (n:=n) (M:=M) ν T : Matrix J J ℝ) x y:ℝ):ℂ)-
        ∑ x,conj (pe β x)*(((Hm (n:=n) (M:=M) ν T*perGen ν n M : Matrix J J ℝ) x y:ℝ):ℂ)) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.add_apply,Matrix.sub_apply]; push_cast; ring
  rw [e0,hD β y,e1,e2,e3,e4,offG_spec hν T β]
  simp only [dc]
  push_cast
  ring

/-! ### `H'` in position space: `H'=\tfrac14(BS-SB)W`, `S=JW`, `W=Ω^{-1}` -/

theorem inv_char {ν : ℝ} (hν : 0<ν) (k : SlabGrid n M) (x : I) :
    ∑ y,((bareRoot ν n M)⁻¹ x y:ℂ)*slabChar k y=(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*slabChar k x := by
  have hP := bare_root_positive (n:=n) (M:=M) hν
  have hu : IsUnit (bareRoot ν n M).det := isUnit_iff_ne_zero.2 hP.det_pos.ne'
  have hW0 : (bareFrequency ν (gridPoint 0 k):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (hν.trans_le (omega_ge hν _)).ne'
  have rc : ∀ z,∑ y,(bareRoot ν n M z y:ℂ)*slabChar k y=(bareFrequency ν (gridPoint 0 k):ℂ)*slabChar k z :=
    root_char hν k
  have e : ∑ y,((bareRoot ν n M)⁻¹ x y:ℂ)*∑ z,(bareRoot ν n M y z:ℂ)*slabChar k z=slabChar k x := by
    have : ∀ z,∑ y,((bareRoot ν n M)⁻¹ x y:ℂ)*(bareRoot ν n M y z:ℂ)=if x=z then 1 else 0 := by
      intro z
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul (bareRoot ν n M) hu) x) z
      rw [Matrix.mul_apply] at h
      have h' := congrArg (fun r : ℝ => (r:ℂ)) h
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,Matrix.one_apply] at h'
      rw [h']; split_ifs <;> simp
    simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc,← sum_mul,this,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  simp only [rc,← mul_assoc,mul_comm _ (bareFrequency ν (gridPoint 0 k):ℂ)] at e
  simp only [mul_assoc,← mul_sum] at e
  rw [← e]
  field_simp

theorem inv_symm {ν : ℝ} (hν : 0<ν) : ((bareRoot ν n M)⁻¹)ᵀ=(bareRoot ν n M)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,bareRoot_symm hν]

/-- `W=Ω^{-1}` on both components. -/
def Wm (ν : ℝ) : Matrix J J ℝ := Matrix.fromBlocks (bareRoot ν n M)⁻¹ 0 0 (bareRoot ν n M)⁻¹

theorem W_left {ν : ℝ} (hν : 0<ν) (β : SlabGrid n M × Bool) (y : J) :
    ∑ x,conj (pe β x)*(Wm (n:=n) (M:=M) ν x y:ℂ)=(bareFrequency ν (gridPoint 0 β.1):ℂ)⁻¹*conj (pe β y) := by
  have hv : conj (vc n M)=vc n M := by simp [vc]
  have hw : bareFrequency ν (gridPoint 0 (-β.1))=bareFrequency ν (gridPoint 0 β.1) := by
    rw [bare_grid_reverse,reverse_frequency]
  have sy : ∀ a b,(bareRoot ν n M)⁻¹ a b=(bareRoot ν n M)⁻¹ b a := fun a b => by
    have := congrFun (congrFun (inv_symm (n:=n) (M:=M) hν) b) a; simpa using this
  have ic : ∀ b : I,∑ a,((bareRoot ν n M)⁻¹ a b:ℂ)*conj (slabChar β.1 a)=
      (bareFrequency ν (gridPoint 0 β.1):ℂ)⁻¹*conj (slabChar β.1 b) := by
    intro b
    simp only [slab_char_conj,← bare_char_reverse,sy _ b]
    rw [inv_char hν (-β.1) b,hw]
  rw [Fintype.sum_sum_type]
  rcases y with y|y
  · simp only [Wm,fromBlocks_apply₁₁,fromBlocks_apply₂₁,zero_apply,Complex.ofReal_zero,mul_zero,
      sum_const_zero,add_zero,pe,Sum.elim_inl,map_mul]
    have : ∑ a,conj (vc n M)*conj (slabChar β.1 a)*conj (energyPolar β.2 false)*((bareRoot ν n M)⁻¹ a y:ℂ)=
        conj (vc n M)*conj (energyPolar β.2 false)*∑ a,((bareRoot ν n M)⁻¹ a y:ℂ)*conj (slabChar β.1 a) := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this,ic]; ring
  · simp only [Wm,fromBlocks_apply₁₂,fromBlocks_apply₂₂,zero_apply,Complex.ofReal_zero,mul_zero,
      sum_const_zero,zero_add,pe,Sum.elim_inr,map_mul]
    have : ∑ a,conj (vc n M)*conj (slabChar β.1 a)*conj (energyPolar β.2 true)*((bareRoot ν n M)⁻¹ a y:ℂ)=
        conj (vc n M)*conj (energyPolar β.2 true)*∑ a,((bareRoot ν n M)⁻¹ a y:ℂ)*conj (slabChar β.1 a) := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this,ic]; ring

theorem lmul (e : SlabGrid n M × Bool → J → ℂ) (A B : Matrix J J ℝ) (β : SlabGrid n M × Bool) (y : J) :
    ∑ x,conj (e β x)*(((A*B : Matrix J J ℝ) x y:ℝ):ℂ)=∑ z,(∑ x,conj (e β x)*(A x z:ℂ))*(B z y:ℂ) := by
  simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring

theorem lam_flipS (ν : ℝ) (β : SlabGrid n M × Bool) : lam ν (flipS β)=-lam ν β := by
  rcases β with ⟨k,s⟩; cases s <;> simp [lam,flipS,waveSign]

theorem lam_sq (ν : ℝ) (β : SlabGrid n M × Bool) : lam ν β^2=bareFrequency ν (gridPoint 0 β.1)^2 := by
  rcases β with ⟨k,s⟩; cases s <;> simp [lam,waveSign]

/-- **`H'` in position space**: `H'=\tfrac14(BS-SB)W` with `S=JW`, `W=Ω^{-1}`; a product of the
cut, the generator and the inverse root, hence local. -/
theorem Hm_pos {ν : ℝ} (hν : 0<ν) (T : ℝ) :
    Hm (n:=n) (M:=M) ν T=(1/4:ℝ) • ((periodicCut205 ν T*(perGen ν n M*Wm ν)-
      (perGen ν n M*Wm ν)*periodicCut205 ν T)*Wm ν) := by
  have hJ := leftEig_of_skew (perGen_tr (n:=n) (M:=M) hν) (perGen_eig (n:=n) (M:=M) hν)
  set B := periodicCut205 (n:=n) (M:=M) ν T
  set S : Matrix J J ℝ := perGen ν n M*Wm ν
  set Ω : SlabGrid n M × Bool → ℂ := fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)
  have hΩ : ∀ β,Ω β ≠ 0 := fun β => Complex.ofReal_ne_zero.2 (hν.trans_le (omega_ge hν _)).ne'
  have hS : ∀ β z,∑ x,conj (pe β x)*(S x z:ℂ)=Complex.I*lam ν β*(Ω β)⁻¹*conj (pe β z) := by
    intro β z
    rw [lmul,Finset.sum_congr rfl (fun w _ => by rw [hJ β w])]
    simp only [mul_assoc,← mul_sum,W_left hν]
    rfl
  have hB : ∀ β z,∑ x,conj (pe β x)*(B x z:ℂ)=cutSym ν T β.1 β.2 β.2*conj (pe β z)+
      cutSym ν T β.1 β.2 (!β.2)*conj (pe (flipS β) z) := fun β z => cut_act2 hν T β z
  have hBS : ∀ β y,∑ x,conj (pe β x)*(((B*S : Matrix J J ℝ) x y:ℝ):ℂ)=
      cutSym ν T β.1 β.2 β.2*(Complex.I*lam ν β*(Ω β)⁻¹*conj (pe β y))+
      cutSym ν T β.1 β.2 (!β.2)*(Complex.I*lam ν (flipS β)*(Ω (flipS β))⁻¹*conj (pe (flipS β) y)) := by
    intro β y
    rw [lmul]
    simp only [hB,add_mul,sum_add_distrib,mul_assoc,← mul_sum,hS]
  have hSB : ∀ β y,∑ x,conj (pe β x)*(((S*B : Matrix J J ℝ) x y:ℝ):ℂ)=
      Complex.I*lam ν β*(Ω β)⁻¹*(cutSym ν T β.1 β.2 β.2*conj (pe β y)+
      cutSym ν T β.1 β.2 (!β.2)*conj (pe (flipS β) y)) := by
    intro β y
    rw [lmul]
    simp only [hS,mul_assoc,← mul_sum,hB]
  refine mat_ext fun β y => ?_
  rw [Hm_act hν]
  have e1a : ∑ x,conj (pe β x)*((((1/4:ℝ) • ((B*S-S*B)*Wm ν) : Matrix J J ℝ) x y:ℝ):ℂ)=
      (1/4:ℂ)*∑ x,conj (pe β x)*((((B*S-S*B)*Wm ν : Matrix J J ℝ) x y:ℝ):ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.smul_apply,smul_eq_mul]; push_cast; ring
  have e1 : ∑ x,conj (pe β x)*((((1/4:ℝ) • ((B*S-S*B)*Wm ν) : Matrix J J ℝ) x y:ℝ):ℂ)=
      (1/4:ℂ)*∑ z,(∑ x,conj (pe β x)*(((B*S : Matrix J J ℝ) x z:ℝ):ℂ)-
        ∑ x,conj (pe β x)*(((S*B : Matrix J J ℝ) x z:ℝ):ℂ))*(Wm (n:=n) (M:=M) ν z y:ℂ) := by
    rw [e1a,lmul]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.sub_apply]; push_cast; ring
  have e2 : ∀ z,(cutSym ν T β.1 β.2 β.2*(Complex.I*lam ν β*(Ω β)⁻¹*conj (pe β z))+
      cutSym ν T β.1 β.2 (!β.2)*(Complex.I*lam ν (flipS β)*(Ω (flipS β))⁻¹*conj (pe (flipS β) z))-
      Complex.I*lam ν β*(Ω β)⁻¹*(cutSym ν T β.1 β.2 β.2*conj (pe β z)+
      cutSym ν T β.1 β.2 (!β.2)*conj (pe (flipS β) z)))=
      (cutSym ν T β.1 β.2 (!β.2)*(Complex.I*lam ν (flipS β)*(Ω (flipS β))⁻¹-Complex.I*lam ν β*(Ω β)⁻¹))*
        conj (pe (flipS β) z) := fun z => by ring
  rw [e1,Finset.sum_congr rfl (fun z _ => by rw [hBS,hSB,e2 z])]
  simp only [mul_assoc,← mul_sum,W_left hν]
  have hfΩ : Ω (flipS β)=Ω β := rfl
  rw [hfΩ,offG_spec hν T β,lam_flipS]
  have hl := lam_sq ν β
  have hl' : (lam ν β:ℂ)^2=(Ω β)^2 := by simp only [Ω]; exact_mod_cast hl
  have hf : (bareFrequency ν (gridPoint 0 (flipS β).1):ℂ)=Ω β := rfl
  push_cast
  rw [hf]
  have key : (lam ν β:ℂ)^2*((Ω β)⁻¹)^2=1 := by
    rw [hl',← mul_pow,mul_inv_cancel₀ (hΩ β),one_pow]
  linear_combination (-(offG ν T β*conj (pe (flipS β) y)))*key+
    ((lam ν β:ℂ)^2*((Ω β)⁻¹)^2*offG ν T β*conj (pe (flipS β) y))*Complex.I_sq

/-! ### `H'` is bounded on tensors -/

theorem Hm_actL {ν : ℝ} (hν : 0<ν) (T : ℝ) :
    ActL pe (Hm (n:=n) (M:=M) ν T) fun β β' => if β'=flipS β then offG ν T β else 0 := by
  intro β y
  rw [Hm_act hν]
  simp only [ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true]

theorem Hm_coef {ν : ℝ} (hν : 0<ν) (T : ℝ) {j : ℕ} (i : Fin j) (Z : Ten J j) (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (legOp (Hm (n:=n) (M:=M) ν T) i Z) α=offG ν T (α i)*tcoef pe Z (legFlip i α) := by
  rw [tcoef_act (Hm_actL hν T) i Z α]
  simp only [ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,legFlip]

theorem Hm_leg_norm {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    ‖legOp (Hm (n:=n) (M:=M) ν T) i Z‖ ≤ (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)*‖Z‖ := by
  set G := (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)
  have hG : 0 ≤ G := (norm_nonneg _).trans (offG_norm hν hT hn hM ((0:SlabGrid n M),true))
  have h2 : ‖legOp (Hm (n:=n) (M:=M) ν T) i Z‖^2 ≤ (G*‖Z‖)^2 := by
    have e : ∑ α,‖tcoef pe Z α‖^2=∑ α,‖tcoef pe Z (legFlipE (n:=n) (M:=M) i α)‖^2 :=
      ((legFlipE i).sum_comp (fun α => ‖tcoef pe Z α‖^2)).symm
    rw [mul_pow,tparseval pe_orth pe_compl Z,e,tparseval pe_orth pe_compl,mul_sum]
    simp only [Hm_coef hν]
    refine sum_le_sum fun α _ => ?_
    rw [norm_mul,mul_pow]
    have := offG_norm hν hT hn hM (α i)
    gcongr
    exact le_of_eq rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hG (norm_nonneg Z)) two_ne_zero).1 h2

/-! ### The commutator in a pairing -/

/-- `[J,H]` on leg `i` equals `[𝖩_j,H_i]`: the other legs commute with `H_i`. -/
theorem comm_leg (A H : Matrix J J ℝ) {j : ℕ} (i : Fin j) (Z : Ten J j) :
    legOp (A*H-H*A) i Z=cSum A (legOp H i Z)-legOp H i (cSum A Z) := by
  simp only [cSum,ContinuousLinearMap.sum_apply,map_sum,← sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [legOp_sub',ContinuousLinearMap.sub_apply,← legOp_mul,← legOp_mul]; rfl
  · intro l _ hl
    have := congrArg (fun F => F Z) (legOp_comm A H hl)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this,sub_self]
  · simp

/-- **The commutator pairs through `𝖢_j`** (growing.tex le:gr-loc: "Replace the commutator by
`[𝖢_j,(H_i')]` ... the pairing then vanishes ... by Lemma gr-weak, (gr-coarse-in)"): for a
bounded functional `φ` with `|φ(𝖢_jY)|≤δ‖Y‖`. -/
theorem comm_pair {j : ℕ} (φ : Ten J j →L[ℝ] ℝ) {cφ δ G : ℝ} (hφ : ∀ W : Ten J j,|φ W| ≤ cφ*‖W‖)
    (Cm A H : Matrix J J ℝ) (hw : ∀ Y : Ten J j,|φ (cSum Cm Y)| ≤ δ*‖Y‖)
    (hH : ∀ (i : Fin j) (Y : Ten J j),‖legOp H i Y‖ ≤ G*‖Y‖)
    (hδ : 0 ≤ δ) (hc : 0 ≤ cφ) (Z : Ten J j) :
    |φ (∑ i,legOp (A*H-H*A) i Z)| ≤
      j*(δ*(G*‖Z‖))+cφ*∑ i,‖cSum A (legOp H i Z)-cSum Cm (legOp H i Z)‖+j*(cφ*(G*‖cSum A Z‖)) := by
  rw [map_sum]
  have b : ∀ i,|φ (legOp (A*H-H*A) i Z)| ≤
      δ*(G*‖Z‖)+cφ*‖cSum A (legOp H i Z)-cSum Cm (legOp H i Z)‖+cφ*(G*‖cSum A Z‖) := by
    intro i
    rw [comm_leg,show cSum A (legOp H i Z)-legOp H i (cSum A Z)=
      cSum Cm (legOp H i Z)+(cSum A (legOp H i Z)-cSum Cm (legOp H i Z))-legOp H i (cSum A Z) by abel]
    rw [map_sub,map_add]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (hφ _))) ?_)
    · exact (hw _).trans (mul_le_mul_of_nonneg_left (hH i Z) hδ)
    · exact (hφ _).trans (mul_le_mul_of_nonneg_left (hH i _) hc)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => b i).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum (s:=Finset.univ) (a:=cφ)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq; ring

end

end SlabHeat3D
