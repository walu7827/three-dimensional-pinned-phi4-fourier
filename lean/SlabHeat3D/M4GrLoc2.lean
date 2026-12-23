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

end

end SlabHeat3D
