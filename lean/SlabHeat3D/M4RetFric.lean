import SlabHeat3D.M4RetTrig

/-!
# M4: le:dir-return, one leg: the friction multiplier against the weight

Proof of le:dir-return: "The same treatment of `𝒫_j`, with the truncated diagonal multiplier
commuting with `S_h` up to additive errors, leaves the real part". On one leg, for
`[a]=∑_i\frac12(g_iσ_i+σ_ig_i)` with real factors `σ_i` and a multiplier `ρ`,
`⟨v,[a]ρv⟩=⟨v,[a\,\mathrm{Re}ρ]v⟩+\frac12∑_i⟨σ_iv,[g_i,ρ]v⟩` exactly (`ret_ident`); the imaginary part of
`ρ` drops out of the real form. The commutator is then bounded by (P2).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem polMat_transpose (σ : SlabGrid n M × Bool → ℂ) : (polMat σ)ᵀ=polMat (fun β => conj (σ β)) := by
  ext x y
  simp only [transpose_apply,polMat,polMatC]
  rw [← Complex.conj_re,map_sum]
  congr 1; refine sum_congr rfl fun β _ => ?_
  simp only [map_mul,Complex.conj_conj]; ring

theorem polMat_add' (σ τ : SlabGrid n M × Bool → ℂ) : polMat (n:=n) (M:=M) (fun β => σ β+τ β)=polMat σ+polMat τ := by
  ext x y; simp only [polMat,polMatC,add_mul,sum_add_distrib,Complex.add_re,add_apply]

theorem polMat_rsmul (r : ℝ) (σ : SlabGrid n M × Bool → ℂ) : polMat (n:=n) (M:=M) (fun β => (r:ℂ)*σ β)=r • polMat σ := by
  ext x y; simp only [polMat,polMatC,smul_apply,smul_eq_mul,mul_assoc,← mul_sum,Complex.re_ofReal_mul]

theorem bil_mulRt {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (a b : X → ℝ) : bil (A*B) a b=bil A a (B *ᵥ b) := by
  unfold bil
  simp only [Matrix.mul_apply,mulVec,dotProduct,mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring

theorem bil_mulLt {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (a b : X → ℝ) : bil (A*B) a b=bil B (Aᵀ *ᵥ a) b := by
  rw [← bil_transpose,transpose_mul,bil_mulRt,bil_transpose]

theorem posJ_tr (c : ℝ → ℝ) : (posJ (n:=n) (M:=M) c)ᵀ=posJ c := by rw [posJ_diag,diagonal_transpose]

/-- `⟨v,(gP+Pg)v⟩=2⟨v,g\,\mathrm{Re}P\,v⟩`: the real form sees `\frac12(P+P^T)`. -/
theorem sym_form (c : ℝ → ℝ) (τ : SlabGrid n M × Bool → ℂ) (v : J → ℝ) :
    bil (posJ c*polMat τ) v v+bil (polMat τ*posJ c) v v=2*bil (posJ c*polMat (fun β => ((τ β).re:ℂ))) v v := by
  have e1 : bil (polMat τ*posJ c) v v=bil (posJ c*polMat (fun β => conj (τ β))) v v := by
    rw [← bil_transpose,transpose_mul,posJ_tr,polMat_transpose]
  have e2 : (fun β => τ β+conj (τ β))=fun β => ((2:ℝ):ℂ)*((τ β).re:ℂ) := by
    funext β; apply Complex.ext <;> simp; ring
  rw [e1,← bil_add,← Matrix.mul_add,← polMat_add',e2,polMat_rsmul,Matrix.mul_smul,bil_smul]

/-- **The exact one-leg identity.** -/
theorem ret_ident {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (σ : ι → SlabGrid n M × Bool → ℂ)
    (hσr : ∀ i β,(σ i β).im=0) (hσ : ∀ i β,σ i (flipB β)=conj (σ i β)) (ρ : SlabGrid n M × Bool → ℂ)
    (hρ : ∀ β,ρ (flipB β)=conj (ρ β)) (v : J → ℝ) :
    bil ((∑ i,(1/2:ℝ) • (posJ (g i)*polMat (σ i)+polMat (σ i)*posJ (g i)))*polMat ρ) v v=
      bil (∑ i,(1/2:ℝ) • (posJ (g i)*polMat (fun β => σ i β*((ρ β).re:ℂ))+
        polMat (fun β => σ i β*((ρ β).re:ℂ))*posJ (g i))) v v+
      ∑ i,(1/2)*bil (posJ (g i)*polMat ρ-polMat ρ*posJ (g i)) ((polMat (σ i))ᵀ *ᵥ v) v := by
  rw [Matrix.sum_mul,bil_fsum,bil_fsum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have m1 := polMat_mul (hσ i) hρ
  have re : ∀ β,(σ i β*ρ β).re=(σ i β).re*(ρ β).re := fun β => by simp [Complex.mul_re,hσr i β]
  have re2 : (fun β => (((σ i β*ρ β).re:ℝ):ℂ))=fun β => σ i β*((ρ β).re:ℂ) := by
    funext β; rw [re]; apply Complex.ext <;> simp [hσr i β]
  have re3 : (fun β => (((σ i β*((ρ β).re:ℂ)).re:ℝ):ℂ))=fun β => σ i β*((ρ β).re:ℂ) := by
    funext β; apply Complex.ext <;> simp [hσr i β]
  have split : (posJ (g i)*polMat (σ i)+polMat (σ i)*posJ (g i))*polMat ρ=
      posJ (g i)*polMat (fun β => σ i β*ρ β)+polMat (fun β => σ i β*ρ β)*posJ (g i)+
      polMat (σ i)*(posJ (g i)*polMat ρ-polMat ρ*posJ (g i)) := by
    rw [Matrix.add_mul,Matrix.mul_assoc,m1,Matrix.mul_assoc,Matrix.mul_sub,← Matrix.mul_assoc (polMat (σ i)) (polMat ρ),m1]
    abel
  rw [smul_mul_assoc,split,bil_smul,bil_add,bil_add,sym_form,re2,bil_smul,bil_add,sym_form,re3,bil_mulLt (polMat (σ i))]
  ring

/-- `|⟨x,σy⟩|≤\frac S2(t‖x‖^2+‖y‖^2/t)`. -/
theorem polMat_bil_half {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) {t : ℝ} (ht : 0<t)
    (x y : J → ℝ) : |bil (polMat σ) x y| ≤ (S/2)*(t*∑ z,x z^2+(∑ z,y z^2)/t) := by
  have k := polMat_bil_sq hS x y
  have X0 : 0 ≤ ∑ z,x z^2 := sum_nonneg fun z _ => sq_nonneg _
  have Y0 : 0 ≤ ∑ z,y z^2 := sum_nonneg fun z _ => sq_nonneg _
  have amgm : (∑ z,x z^2)*(∑ z,y z^2) ≤ ((t*∑ z,x z^2+(∑ z,y z^2)/t)/2)^2 := by
    have e : ((t*∑ z,x z^2+(∑ z,y z^2)/t)/2)^2-(∑ z,x z^2)*(∑ z,y z^2)=((t*∑ z,x z^2-(∑ z,y z^2)/t)/2)^2 := by
      field_simp; ring
    nlinarith [sq_nonneg ((t*∑ z,x z^2-(∑ z,y z^2)/t)/2)]
  have r0 : 0 ≤ (S/2)*(t*∑ z,x z^2+(∑ z,y z^2)/t) := by positivity
  apply abs_le_of_sq_le_sq _ r0
  have e : ((S/2)*(t*∑ z,x z^2+(∑ z,y z^2)/t))^2=S^2*((t*∑ z,x z^2+(∑ z,y z^2)/t)/2)^2 := by ring
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left amgm (sq_nonneg S)]

/-- `‖σ^Tv‖^2≤S^2‖v‖^2`. -/
theorem polMat_tvec {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) (v : J → ℝ) :
    ∑ x,((polMat σ)ᵀ *ᵥ v) x^2 ≤ S^2*∑ x,v x^2 := by
  set w := (polMat σ)ᵀ *ᵥ v
  have e : ∑ x,w x^2=bil (polMat σ) v w := by
    simp only [w,bil,mulVec,dotProduct,transpose_apply,sq,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have k := polMat_bil_sq hS v w
  rw [← e] at k
  have W0 : 0 ≤ ∑ x,w x^2 := sum_nonneg fun z _ => sq_nonneg _
  have V0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun z _ => sq_nonneg _
  rcases W0.eq_or_lt with h0|h0
  · rw [← h0]; positivity
  · have : (∑ x,w x^2)*(∑ x,w x^2) ≤ (S^2*∑ x,v x^2)*(∑ x,w x^2) := by nlinarith
    exact le_of_mul_le_mul_right this h0

theorem bil_scale {X : Type*} [Fintype X] (A : Matrix X X ℝ) {t : ℝ} (ht : t ≠ 0) (x y : X → ℝ) :
    bil A (fun z => t*x z) (fun z => t⁻¹*y z)=bil A x y := by
  unfold bil; refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  field_simp

theorem faceBand_le (R : ℕ) (y : J → ℝ) : bil (faceBand (n:=n) (M:=M) R) y y ≤ ∑ x,y x^2 := by
  rw [faceBand_bil]; exact sum_le_sum fun x _ => by split_ifs <;> simp [sq_nonneg]

/-- **The commutator term, bounded** (`(P2)` with a trigonometric approximation `τ` of `ρ`). -/
theorem comm_term {κ : Type} [Fintype κ] (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) {g : ℝ → ℝ} {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    (hgL : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g x-g y| ≤ L*|x-y|) (hG : ∀ x ∈ Set.Icc (0:ℝ) 1,|g x| ≤ G)
    {ρ σ : SlabGrid n M × Bool → ℂ} {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hρτ : ∀ β,‖ρ β-trigSym c h β‖ ≤ ε)
    (hσB : ∀ β,‖σ β‖ ≤ B) {t : ℝ} (ht : 0<t) (v : J → ℝ) :
    |bil (posJ g*polMat ρ-polMat ρ*posJ g) ((polMat σ)ᵀ *ᵥ v) v| ≤
      ((ε/2)*(1+G^2)*(B^2+1)+(∑ i,∑ s,‖c i s‖)*((L*R/n)*(t^2*B^2+1/t^2)+2*G*(t^2*B^2)))*∑ x,v x^2+
        2*G*(∑ i,∑ s,‖c i s‖)*(1/t^2)*bil (faceBand R) v v := by
  set u := (polMat σ)ᵀ *ᵥ v
  set P := polMat (trigSym (n:=n) (M:=M) c h)
  set D := polMat (fun β => ρ β-trigSym (n:=n) (M:=M) c h β)
  set Cs := ∑ i,∑ s,‖c i s‖
  have hCs : 0 ≤ Cs := sum_nonneg fun i _ => sum_nonneg fun s _ => norm_nonneg _
  have hu := polMat_tvec hσB hB v
  set V := ∑ x,v x^2
  have hV : 0 ≤ V := sum_nonneg fun z _ => sq_nonneg _
  set U := ∑ x,u x^2
  have hU0 : 0 ≤ U := sum_nonneg fun z _ => sq_nonneg _
  have hsplit : polMat ρ=P+D := by
    have := polMat_sub (n:=n) (M:=M) ρ (trigSym c h)
    have e : (ρ-trigSym (n:=n) (M:=M) c h)=fun β => ρ β-trigSym (n:=n) (M:=M) c h β := rfl
    rw [e] at this; simp only [D,P,← this]; abel
  have hcomm : posJ g*polMat ρ-polMat ρ*posJ g=(posJ g*P-P*posJ g)+(posJ g*D-D*posJ g) := by
    rw [hsplit,Matrix.mul_add,Matrix.add_mul]; abel
  rw [hcomm,bil_add]
  refine (abs_add_le _ _).trans ?_
  -- the trigonometric part, with the scaling `t`
  have T1 := comm_trig (n:=n) (M:=M) c h hR hh hL hG0 hgL hG (fun z => t*u z) (fun z => t⁻¹*v z)
  rw [bil_scale _ ht.ne'] at T1
  have sq1 : ∑ x,(t*u x)^2=t^2*U := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have sq2 : ∑ x,(t⁻¹*v x)^2=1/t^2*V := by rw [mul_sum]; exact sum_congr rfl fun x _ => by field_simp
  have fb1 : bil (faceBand (n:=n) (M:=M) R) (fun z => t*u z) (fun z => t*u z) ≤ t^2*(B^2*V) := by
    have := faceBand_le (n:=n) (M:=M) R (fun z => t*u z)
    rw [sq1] at this; exact this.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have fb2 : bil (faceBand (n:=n) (M:=M) R) (fun z => t⁻¹*v z) (fun z => t⁻¹*v z)=1/t^2*bil (faceBand R) v v := by
    rw [faceBand_bil,faceBand_bil,mul_sum]; refine sum_congr rfl fun x _ => ?_
    split_ifs <;> field_simp <;> ring
  rw [sq1,sq2,fb2] at T1
  have hUB : t^2*U ≤ t^2*(B^2*V) := mul_le_mul_of_nonneg_left hu (by positivity)
  have a0 : 0 ≤ L*R/n := by positivity
  have T1' : |bil (posJ g*P-P*posJ g) u v| ≤ Cs*((L*R/n)*(t^2*(B^2*V)+1/t^2*V)+2*G*(t^2*(B^2*V)+1/t^2*bil (faceBand R) v v)) := by
    refine T1.trans (mul_le_mul_of_nonneg_left ?_ hCs)
    have := mul_le_mul_of_nonneg_left hUB a0
    have := mul_le_mul_of_nonneg_left fb1 (by linarith : (0:ℝ) ≤ 2*G)
    nlinarith
  -- the uniform remainder
  have hD : ∀ β,‖ρ β-trigSym (n:=n) (M:=M) c h β‖ ≤ ε := hρτ
  have T2 : |bil (posJ g*D-D*posJ g) u v| ≤ (ε/2)*(1+G^2)*(B^2+1)*V := by
    rw [bil_sub,posJ_diag,bil_diag_left,bil_diag_right]
    have gb : ∀ (y : J → ℝ),∑ x,(g ((lay x:ℝ)/n)*y x)^2 ≤ G^2*∑ x,y x^2 := fun y => by
      rw [mul_sum]; refine sum_le_sum fun x _ => ?_
      rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := hG _ (lay_div_mem x); rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have k1 := polMat_bil_half hD hε one_pos (fun x => g ((lay x:ℝ)/n)*u x) v
    have k2 := polMat_bil_half hD hε one_pos u (fun x => g ((lay x:ℝ)/n)*v x)
    have g1 := gb u; have g2 := gb v
    simp only [one_mul,div_one] at k1 k2
    have e3 := abs_sub (bil D (fun x => g ((lay x:ℝ)/n)*u x) v) (bil D u (fun x => g ((lay x:ℝ)/n)*v x))
    have hG2 : 0 ≤ G^2 := sq_nonneg _
    have : (ε/2)*((G^2*U+V)+(U+G^2*V)) ≤ (ε/2)*(1+G^2)*(B^2+1)*V := by
      have h1 : (G^2*U+V)+(U+G^2*V) ≤ (1+G^2)*(B^2*V)+(1+G^2)*V := by nlinarith
      have h2 : (1+G^2)*(B^2*V)+(1+G^2)*V=(1+G^2)*(B^2+1)*V := by ring
      nlinarith
    have h3 : (ε/2)*(∑ x,(g ((lay x:ℝ)/n)*u x)^2+V)+(ε/2)*(U+∑ x,(g ((lay x:ℝ)/n)*v x)^2) ≤ (ε/2)*((G^2*U+V)+(U+G^2*V)) := by
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right g1 V) (add_le_add_left g2 U)) (by positivity : (0:ℝ) ≤ ε/2)
      linarith
    linarith
  have e : ((ε/2)*(1+G^2)*(B^2+1)+Cs*((L*R/n)*(t^2*B^2+1/t^2)+2*G*(t^2*B^2)))*V+2*G*Cs*(1/t^2)*bil (faceBand R) v v=
      Cs*((L*R/n)*(t^2*(B^2*V)+1/t^2*V)+2*G*(t^2*(B^2*V)+1/t^2*bil (faceBand R) v v))+(ε/2)*(1+G^2)*(B^2+1)*V := by ring
  rw [e]; linarith

/-- **One leg, quantitative**: `⟨v,[a]ρv⟩` against `⟨v,[a\,\mathrm{Re}ρ]v⟩`. -/
theorem ret_q {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (σ : ι → SlabGrid n M × Bool → ℂ)
    (hσr : ∀ i β,(σ i β).im=0) (hσ : ∀ i β,σ i (flipB β)=conj (σ i β)) (ρ : SlabGrid n M × Bool → ℂ)
    (hρ : ∀ β,ρ (flipB β)=conj (ρ β)) (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    (hgL : ∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g i x-g i y| ≤ L*|x-y|)
    (hG : ∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g i x| ≤ G) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hρτ : ∀ β,‖ρ β-trigSym c h β‖ ≤ ε) (hσB : ∀ i β,‖σ i β‖ ≤ B) {t : ℝ} (ht : 0<t) (v : J → ℝ) :
    |bil ((∑ i,(1/2:ℝ) • (posJ (g i)*polMat (σ i)+polMat (σ i)*posJ (g i)))*polMat ρ) v v-
      bil (∑ i,(1/2:ℝ) • (posJ (g i)*polMat (fun β => σ i β*((ρ β).re:ℂ))+
        polMat (fun β => σ i β*((ρ β).re:ℂ))*posJ (g i))) v v| ≤
      (Fintype.card ι:ℝ)*((1/2)*((ε/2)*(1+G^2)*(B^2+1)+(∑ i,∑ s,‖c i s‖)*((L*R/n)*(t^2*B^2+1/t^2)+
        2*G*(t^2*B^2))))*∑ x,v x^2+
      (Fintype.card ι:ℝ)*((1/2)*(2*G*(∑ i,∑ s,‖c i s‖)*(1/t^2)))*bil (faceBand R) v v := by
  rw [ret_ident g σ hσr hσ ρ hρ v,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i,|(1/2)*bil (posJ (g i)*polMat ρ-polMat ρ*posJ (g i)) ((polMat (σ i))ᵀ *ᵥ v) v| ≤
      (1/2)*((ε/2)*(1+G^2)*(B^2+1)+(∑ i,∑ s,‖c i s‖)*((L*R/n)*(t^2*B^2+1/t^2)+2*G*(t^2*B^2)))*∑ x,v x^2+
      (1/2)*(2*G*(∑ i,∑ s,‖c i s‖)*(1/t^2))*bil (faceBand R) v v := by
    intro i
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have := comm_term c h hR hh hL hG0 (hgL i) (hG i) hε hB hρτ (hσB i) ht v
    nlinarith
  refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]; ring

/-- The sampled complex symbol `σ(k,s)=ρ_s(k)`. -/
def sampleC (ρ : Bool → SlabWave → ℂ) (β : SlabGrid n M × Bool) : ℂ := ρ β.2 (gwv β.1)

theorem sampleC_flip {ρ : Bool → SlabWave → ℂ} (hρ : ∀ s k,ρ (!s) (-k)=conj (ρ s k)) (β : SlabGrid n M × Bool) :
    sampleC ρ (flipB β)=conj (sampleC ρ β) := by
  simp only [sampleC,flipB,Equiv.coe_fn_mk,gwv_neg,hρ]

/-- **One leg** (directional.tex, proof of le:dir-return, `𝒫_j` part): for Lipschitz position factors,
real wave-number factors `A_i` and a continuous multiplier `ρ` with `ρ_{-s}(-k)=\overline{ρ_s(k)}`,
`⟨v,[a]ρv⟩≥⟨v,[a\,\mathrm{Re}ρ]v⟩` up to `ζ‖v‖^2` and a face band, for `n≥N`. -/
theorem fric_leg {ι : Type} [Fintype ι] {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) {B : ℝ} (hB : 0 ≤ B)
    (ρ : Bool → SlabWave → ℂ) (hρc : ∀ s,Continuous (ρ s))
    (hρ : ∀ s k,ρ (!s) (-k)=conj (ρ s k)) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ (g : ι → ℝ → ℝ),
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g i x-g i y| ≤ L*|x-y|) →
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g i x| ≤ G) →
    ∀ (A : ι → Bool → SlabWave → ℝ),(∀ i s k,A i (!s) (-k)=A i s k) → (∀ i s k,|A i s k| ≤ B) →
    ∀ n ≥ N,∀ M (_ : NeZero M) (v : SlabCoord (Site n M) → ℝ),
      |bil (quantSymC g A*polMat (sampleC ρ)) v v-bil (quantSymC g (fun i s k => A i s k*(ρ s k).re)) v v| ≤
        ζ*∑ x,v x^2+C*bil (faceBand R) v v := by
  classical
  set m : ℝ := (Fintype.card ι:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set ε := ζ/(m*(1+G^2)*(B^2+1)+1)
  have hε : 0<ε := by positivity
  obtain ⟨H,c,hc⟩ := trig_approx ρ hρc hε
  set Cs := ∑ e : {e // e ∈ H},∑ s,‖c e s‖
  have hCs : 0 ≤ Cs := sum_nonneg fun i _ => sum_nonneg fun s _ => norm_nonneg _
  set t2 := ζ/(3*(m*Cs*G*B^2+1))
  have ht2 : 0<t2 := by positivity
  set t := Real.sqrt t2
  have ht : 0<t := Real.sqrt_pos.mpr ht2
  have htt : t^2=t2 := Real.sq_sqrt ht2.le
  set R : ℕ := H.sup fun e => e.1.natAbs
  have hh : ∀ e : {e // e ∈ H},|(e.1).1| ≤ (R:ℤ) := fun e => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f:=fun e : ℤ × ℤ × ℤ => e.1.natAbs) e.2
  set K := 3*m*Cs*L*R*(t2*B^2+1/t2)/(2*ζ)
  refine ⟨R,⌈K⌉₊+2*R+1,m*((1/2)*(2*G*Cs*(1/t2))),by positivity,fun g hgL hG A hA hAB n hn M _ v => ?_⟩
  have hR : 2*R<n+1 := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn1
  have hnK : K ≤ n := by
    have := Nat.le_ceil K; have : (⌈K⌉₊:ℝ) ≤ n := by exact_mod_cast (by omega : ⌈K⌉₊ ≤ n)
    linarith
  have hσr : ∀ i β,(sampleSym (n:=n) (M:=M) (A i) β).im=0 := fun i β => by simp [sampleSym]
  have hσf : ∀ i β,sampleSym (n:=n) (M:=M) (A i) (flipB β)=conj (sampleSym (A i) β) := fun i β =>
    sampleSym_flip (hA i) β
  have hσB : ∀ i β,‖sampleSym (n:=n) (M:=M) (A i) β‖ ≤ B := fun i β => by
    simp only [sampleSym,Complex.norm_real,Real.norm_eq_abs]; exact hAB i _ _
  have hτ : ∀ β,‖sampleC (n:=n) (M:=M) ρ β-trigSym c (fun e => e.1) β‖ ≤ ε := fun β => by
    rw [norm_sub_rev]; exact (hc β.2 (gwv β.1)).le
  have key := ret_q (n:=n) (M:=M) g (fun i => sampleSym (A i)) hσr hσf (sampleC ρ) (sampleC_flip hρ) c (fun e => e.1)
    hR hh hL hG0 hgL hG hε.le hB hτ hσB ht v
  have e1 : quantSymC (n:=n) (M:=M) g A=∑ i,(1/2:ℝ) • (posJ (g i)*polMat (sampleSym (A i))+
      polMat (sampleSym (A i))*posJ (g i)) := rfl
  have e2 : quantSymC (n:=n) (M:=M) g (fun i s k => A i s k*(ρ s k).re)=∑ i,(1/2:ℝ) • (posJ (g i)*
      polMat (fun β => sampleSym (A i) β*((sampleC ρ β).re:ℂ))+polMat (fun β => sampleSym (A i) β*
      ((sampleC ρ β).re:ℂ))*posJ (g i)) := by
    unfold quantSymC; refine sum_congr rfl fun i _ => ?_
    have : sampleSym (n:=n) (M:=M) (fun s k => A i s k*(ρ s k).re)=fun β => sampleSym (A i) β*((sampleC ρ β).re:ℂ) := by
      funext β; simp [sampleSym,sampleC]
    rw [this]
  rw [e1,e2]
  refine key.trans ?_
  rw [htt]
  have V0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun z _ => sq_nonneg _
  have F0 : 0 ≤ bil (faceBand (n:=n) (M:=M) R) v v := by
    rw [faceBand_bil]; exact sum_nonneg fun x _ => by split_ifs <;> simp [sq_nonneg]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ V0) le_rfl
  -- the coefficient is at most `ζ`
  have c1 : m*((1/2)*((ε/2)*(1+G^2)*(B^2+1))) ≤ ζ/3 := by
    have : m*(1+G^2)*(B^2+1)*ε ≤ ζ := by
      simp only [ε]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg G,sq_nonneg B]
    nlinarith
  have c2 : m*((1/2)*(Cs*(2*G*(t2*B^2)))) ≤ ζ/3 := by
    have : m*Cs*G*B^2*t2 ≤ ζ/3 := by
      simp only [t2]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have : 0 ≤ m*Cs*G*B^2 := by positivity
      nlinarith
    nlinarith
  have c3 : m*((1/2)*(Cs*((L*R/n)*(t2*B^2+1/t2)))) ≤ ζ/3 := by
    have q0 : 0 ≤ m*Cs*L*R*(t2*B^2+1/t2) := by positivity
    have : m*Cs*L*R*(t2*B^2+1/t2)/n ≤ 2*ζ/3 := by
      rw [div_le_iff₀ hn0]
      have : K*(2*ζ/3) ≤ n*(2*ζ/3) := mul_le_mul_of_nonneg_right hnK (by positivity)
      have e : K*(2*ζ/3)=m*Cs*L*R*(t2*B^2+1/t2) := by simp only [K]; field_simp
      linarith
    have e : m*((1/2)*(Cs*((L*R/n)*(t2*B^2+1/t2))))=(1/2)*(m*Cs*L*R*(t2*B^2+1/t2)/n) := by ring
    rw [e]; linarith
  have e : m*((1/2)*((ε/2)*(1+G^2)*(B^2+1)+Cs*((L*R/n)*(t2*B^2+1/t2)+2*G*(t2*B^2))))=
      m*((1/2)*((ε/2)*(1+G^2)*(B^2+1)))+m*((1/2)*(Cs*((L*R/n)*(t2*B^2+1/t2))))+m*((1/2)*(Cs*(2*G*(t2*B^2)))) := by ring
  rw [e]; linarith

end
end SlabHeat3D
