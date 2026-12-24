import SlabHeat3D.M4DirDiag

/-!
# M4: the readout `[v_s∂_xa_s]` of the first-order term

directional.tex, the realization and le:dir-transport: the polarization-diagonal half of the
first-order term is the symmetric product of the position factor with the periodically sampled
wave-number factor, `[v_s∂_xa_s]`, up to `O(1/n)` and face terms. This file collects the
bilinear-form bookkeeping on `y=(m,p)` and the exact algebra; the estimates are `sym_mid_form`,
`posComm_form` and `first_polMat`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The bilinear form of a matrix. -/
def bil {X : Type*} [Fintype X] (A : Matrix X X ℝ) (y z : X → ℝ) : ℝ := ∑ a,∑ b,y a*A a b*z b

theorem bil_add {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (y z : X → ℝ) : bil (A+B) y z=bil A y z+bil B y z := by
  simp only [bil,add_apply,← sum_add_distrib]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_sub {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (y z : X → ℝ) : bil (A-B) y z=bil A y z-bil B y z := by
  simp only [bil,sub_apply,← sum_sub_distrib]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_smul {X : Type*} [Fintype X] (r : ℝ) (A : Matrix X X ℝ) (y z : X → ℝ) : bil (r • A) y z=r*bil A y z := by
  simp only [bil,smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_fromBlocks (A B C D : Matrix I I ℝ) (y z : J → ℝ) :
    bil (fromBlocks A B C D) y z=bil A (y ∘ Sum.inl) (z ∘ Sum.inl)+bil B (y ∘ Sum.inl) (z ∘ Sum.inr)+
      bil C (y ∘ Sum.inr) (z ∘ Sum.inl)+bil D (y ∘ Sum.inr) (z ∘ Sum.inr) := by
  simp only [bil,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Function.comp,sum_add_distrib]
  ring

/-- The position multiplier on both components. -/
def posJ (c : ℝ → ℝ) : Matrix J J ℝ := fromBlocks (posMul c) 0 0 (posMul c)

theorem rotS_posJ (c : ℝ → ℝ) : (rotS : Matrix J J ℝ)*posJ c=posJ c*rotS := by
  rw [rotS,posJ,fromBlocks_multiply,fromBlocks_multiply]; simp

/-- **The polarization-diagonal half commutes with the symmetric product by a position factor**:
`½(G-SGS)=½(ΦP_d+P_dΦ)` for `G=½(ΦP+PΦ)`, `P_d=½(P-SPS)`, since `S` commutes with `Φ`. -/
theorem diag_half_sym (c : ℝ → ℝ) (P : Matrix J J ℝ) :
    (1/2:ℝ) • ((1/2:ℝ) • (posJ c*P+P*posJ c)-rotS*((1/2:ℝ) • (posJ c*P+P*posJ c))*rotS)=
      (1/2:ℝ) • (posJ c*((1/2:ℝ) • (P-rotS*P*rotS))+((1/2:ℝ) • (P-rotS*P*rotS))*posJ c) := by
  have h := rotS_posJ (n:=n) (M:=M) c
  have e1 : (rotS : Matrix J J ℝ)*(posJ c*P)*rotS=posJ c*(rotS*P*rotS) := by
    rw [← Matrix.mul_assoc,h]; simp only [Matrix.mul_assoc]
  have e2 : (rotS : Matrix J J ℝ)*(P*posJ c)*rotS=(rotS*P*rotS)*posJ c := by
    simp only [Matrix.mul_assoc,← h]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.mul_sub,Matrix.sub_mul,smul_sub,smul_add,e1,e2]
  module

/-- The normal difference profile `f(δ-1)-f(δ+1)` of the first-order term. -/
def ndiff (f : ℤ → Face M → ℝ) : ℤ → Face M → ℝ := fun d y => f (d-1) y-f (d+1) y

/-- Both layers interior. -/
def bothInt (l l' : I) : Prop := 0<l.1.val ∧ l.1.val<n ∧ 0<l'.1.val ∧ l'.1.val<n

instance (l l' : I) : Decidable (bothInt l l') := by unfold bothInt; infer_instance

/-- **First-order expansion in `1/n`, as a quadratic form** (le:dir-transport, "expand the
midpoint coefficients to first order in `1/n`; the second-order remainder times `n` is
negligible"): on interior pairs, `n([K_H,E_c]-\text{tail})` is the midpoint kernel
`E_{gc'}(ndiff f)` up to `gB/(2n)·F_1`. -/
theorem first_form (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) {c c1 c2 : ℝ → ℝ} {B : ℝ}
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c (c1 x) x) (hc1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c1 (c2 x) x)
    (hB : ∀ x ∈ Set.Icc (0:ℝ) 1,|c2 x| ≤ B) (f : ℤ → Face M → ℝ) {F1 : ℝ}
    (hF : ∀ l : I,∑ l' : I,(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hF' : ∀ l' : I,∑ l : I,(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1) (x z : I → ℝ) :
    |∑ l,∑ l',x l*(if bothInt l l' then (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' else 0)*z l'| ≤
      g*B/(2*n)*F1*((1/2)*∑ l,x l^2+(1/2)*∑ l,z l^2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  set k := g*B/(2*n)
  have hk : 0 ≤ k := by positivity
  set A : I → I → ℝ := fun l l' => k*(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)))
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => by positivity
  have pt : ∀ l l',|(if bothInt l l' then (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' else 0)| ≤ A l l' := by
    intro l l'
    split_ifs with h
    · obtain ⟨h0,h1,h0',h1'⟩ := h
      have := mid_comm_first ν g ε hg v hc hc1 hB f l l' h0 h1 h0' h1'
      have e : midK n (fun y => g*c1 y) (ndiff f) l l'=g*c1 ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*
          (f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2)) := by
        simp only [midK,ndiff]
      rw [e]; simpa only [A,ndiff] using this
    · rw [abs_zero]; exact hA0 l l'
  have row : ∀ l,∑ l',A l l' ≤ k*F1 := fun l => by
    simp only [A,← mul_sum]; exact mul_le_mul_of_nonneg_left (hF l) hk
  have col : ∀ l',∑ l,A l l' ≤ k*F1 := fun l' => by
    simp only [A,← mul_sum]; exact mul_le_mul_of_nonneg_left (hF' l') hk
  calc _ ≤ ∑ l,∑ l',A l l'*(abs (x l))*(abs (z l')) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun l' _ => ?_))
        rw [abs_mul,abs_mul]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pt l l') (abs_nonneg (x l))) (abs_nonneg (z l'))
        linarith
    _ ≤ (1/2)*∑ l,k*F1*x l^2+(1/2)*∑ l,k*F1*z l^2 := wschur_le A hA0 _ _ row col x z
    _=_ := by simp only [← mul_sum]; ring

theorem ndiff_range {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) : NRange (R+1) (ndiff f) := by
  intro d y hd
  simp only [ndiff]
  rw [hf _ _ (by rw [lt_abs] at hd ⊢; push_cast at hd; omega),hf _ _ (by rw [lt_abs] at hd ⊢; push_cast at hd; omega),
    sub_zero]

/-- **The rest is confined to the fixed face band** (le:dir-transport, "terms confined to a fixed
face band, coming from the cut bonds, the free ends…"): off interior pairs, the first-order
remainder vanishes unless both layers have depth at most `R+1`. -/
theorem first_face (ν g ε : ℝ) (v : Field n M) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f)
    (c c1 : ℝ → ℝ) (l l' : I) (hi : ¬ bothInt l l')
    (hne : (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' ≠ 0) :
    depthR l ≤ (R+1:ℕ) ∧ depthR l' ≤ (R+1:ℕ) := by
  have near : l.1.val ≤ l'.1.val+(R+1) ∧ l'.1.val ≤ l.1.val+(R+1) := by
    by_contra hc
    have hc' : R+2 ≤ l.1.val-l'.1.val ∨ R+2 ≤ l'.1.val-l.1.val := by omega
    apply hne
    rw [mid_comm_range ν g ε v hf c l l' hc',midK_range hf c l l' (by omega),
      midK_range (ndiff_range hf) _ l l' (by omega)]
    ring
  have hl := l.1.isLt; have hl' := l'.1.isLt
  unfold bothInt at hi
  unfold depthR
  constructor <;> (norm_cast; omega)

/-- **Moving a local kernel past a position factor, followed by another local kernel**:
`|⟨x,[W,Φ_c]Pz⟩|≤\frac Ln Q_c\,\frac12(\|x\|^2_{ρ_0}+AK\|z\|^2_{ρ_0})` when the rows of `P` have
absolute sums `≤A` and its `ρ_0`-weighted columns `≤Kρ_0`. -/
theorem posComm_mul_form (W P : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) {A K : ℝ} (hA : ∀ l,∑ u,(abs (P l u)) ≤ A)
    (hK : ∀ u,∑ l,rho0 t l*(abs (P l u)) ≤ K*rho0 t u) (x z : I → ℝ) :
    |∑ l,∑ l',x l*((W*posMul c-posMul c*W)*P : Matrix I I ℝ) l l'*z l'| ≤
      L/n*(Q*(2*(1+1/(t/2)))^3)*((1/2)*∑ l,rho0 t l*x l^2+(1/2)*(A*K*∑ l,rho0 t l*z l^2)) := by
  set C := (W*posMul c-posMul c*W : Matrix I I ℝ)
  set w : I → ℝ := fun u => ∑ l',P u l'*z l'
  have e : ∑ l,∑ l',x l*(C*P) l l'*z l'=∑ l,∑ u,x l*C l u*w u := by
    refine sum_congr rfl fun l _ => ?_
    simp only [w,Matrix.mul_apply,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun l' _ => by ring
  rw [e]
  refine (posComm_form W hQ ht hW hL hc x w).trans ?_
  have hw := weight_conj P (rho0 t) (fun l => rho0_nonneg ht l) hA hK z
  have h0 : 0 ≤ L/n*(Q*(2*(1+1/(t/2)))^3) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h0
  simp only [w]; linarith

theorem posMul_tr (c : ℝ → ℝ) : (posMul (n:=n) (M:=M) c)ᵀ=posMul c := by
  simp [posMul]

/-- **Energy coordinates of a symmetric product**: with `m=Um_e`, the even first-order term
`⟨m,\frac12(ΦP+PΦ)p⟩` becomes the symmetric product of `posJ Φ` with the energy matrix
`F=\begin{pmatrix}0&UP/2\\P^TU/2&0\end{pmatrix}`, plus the commutator term `[U,Φ]P/4`. -/
theorem energy_sym (U P : Matrix I I ℝ) (c : ℝ → ℝ) :
    let Φ := posMul (n:=n) (M:=M) c
    let Ps := (1/2:ℝ) • (Φ*P+P*Φ)
    let F : Matrix J J ℝ := fromBlocks 0 ((1/2:ℝ) • (U*P)) ((1/2:ℝ) • (Pᵀ*U)) 0
    fromBlocks U 0 0 1*fromBlocks 0 ((1/2:ℝ) • Ps) ((1/2:ℝ) • Psᵀ) 0*fromBlocks U 0 0 1=
      (1/2:ℝ) • (posJ c*F+F*posJ c)+
        fromBlocks 0 ((1/4:ℝ) • ((U*Φ-Φ*U)*P)) ((1/4:ℝ) • (Pᵀ*(Φ*U-U*Φ))) 0 := by
  intro Φ Ps F
  have hΦ : Φᵀ=Φ := posMul_tr c
  have hPs : Psᵀ=(1/2:ℝ) • (Pᵀ*Φ+Φ*Pᵀ) := by
    simp only [Ps,transpose_smul,transpose_add,transpose_mul,hΦ]
  rw [hPs]
  simp only [F,posJ,fromBlocks_multiply,fromBlocks_smul,fromBlocks_add]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_one,Matrix.one_mul,smul_zero]
  congr 1
  · simp only [Ps,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
    module
  · simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
    module

theorem bil_rot (A : Matrix J J ℝ) (y : J → ℝ) :
    bil (rotS*A*rotS) y y=-bil A (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c) (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c) := by
  unfold bil
  rw [pair_right,pair_left]
  have e : ∀ a,∑ c,(rotS : Matrix J J ℝ) c a*y c=-∑ c,(rotS : Matrix J J ℝ) a c*y c := by
    intro a
    rw [← neg_one_smul ℝ (∑ c,_),smul_sum]
    refine sum_congr rfl fun c _ => ?_
    have : (rotS : Matrix J J ℝ) c a=-(rotS : Matrix J J ℝ) a c := by
      rcases a with a|a <;> rcases c with c|c <;> simp [rotS,Matrix.one_apply,eq_comm]
    rw [this]; simp
  simp only [e,neg_mul,sum_neg_distrib]

/-- **A form bound passes to the polarization-diagonal half** when the bound is invariant under
the polarization rotation `S` (as the face-weighted sums are, `wsum_rotR`). -/
theorem diag_dev (A : Matrix J J ℝ) (Ψ : (J → ℝ) → ℝ) (hΨ : ∀ w,|bil A w w| ≤ Ψ w) (y : J → ℝ)
    (hrot : Ψ (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c)=Ψ y) :
    |bil ((1/2:ℝ) • (A-rotS*A*rotS)) y y| ≤ Ψ y := by
  rw [bil_smul,bil_sub,bil_rot]
  have h1 := hΨ y
  have h2 := hΨ (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c)
  rw [hrot] at h2
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have := abs_add_le (bil A y y) (bil A (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c) (fun b => ∑ c,(rotS : Matrix J J ℝ) b c*y c))
  rw [sub_neg_eq_add]
  linarith

theorem bil_transpose {X : Type*} [Fintype X] (A : Matrix X X ℝ) (y z : X → ℝ) : bil Aᵀ y z=bil A z y := by
  unfold bil; rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [transpose_apply]; ring

/-- The symmetric product of the position factor with the periodized kernel. -/
def symK (c : ℝ → ℝ) (f : ℤ → Face M → ℝ) : Matrix I I ℝ :=
  (1/2:ℝ) • (posMul c*perK (wrapP f)+perK (wrapP f)*posMul c)

/-- The periodized profile has row and column absolute sums `≤F_1`. -/
def GoodWrap (F1 : ℝ) (f : ℤ → Face M → ℝ) : Prop :=
  (∀ v : I,∑ u : I,(abs (wrapP f (v-u))) ≤ F1) ∧ (∀ v : I,∑ u : I,(abs (wrapP f (u-v))) ≤ F1)

/-- **The physical first-order matrix against its symmetric-product form** (both the even and
the odd profile): the form of the difference is at most
`\frac32(\frac{LR}{2n}F_1\|v\|^2+c_0F_1\|v\|^2_{ρ_F})`. -/
theorem phys_dev {L c0 F1 t : ℝ} {R : ℕ} (hL : 0 ≤ L) (hR : 2*R<n+1) (ht : 0<t)
    {cE cO : ℝ → ℝ} {fE fO : ℤ → Face M → ℝ}
    (gE : GoodMid (n:=n) L c0 R F1 cE fE) (gO : GoodMid (n:=n) L c0 R F1 cO fO)
    (wE : GoodWrap (n:=n) F1 fE) (wO : GoodWrap (n:=n) F1 fO) (v : J → ℝ) :
    let dE := midK n cE fE-symK (n:=n) cE fE
    let dO := midK n cO fO-symK (n:=n) cO fO
    |bil (fromBlocks 0 ((1/2:ℝ) • dE) ((1/2:ℝ) • dEᵀ) (-((1/2:ℝ) • (dO+dOᵀ)))) v v| ≤
      (3/2)*(L*R/(2*n)*F1*wsum (fun _ => 1) v+c0*F1*wsum (rhoF t R) v) := by
  intro dE dO
  obtain ⟨hcE,hcE0,hfE,hFE,hFE'⟩ := gE
  obtain ⟨hcO,hcO0,hfO,hFO,hFO'⟩ := gO
  have bE := sym_mid_form hL hcE hcE0 hR hfE hFE hFE' wE.1 wE.2 ht (v ∘ Sum.inl) (v ∘ Sum.inr)
  have bO := sym_mid_form hL hcO hcO0 hR hfO hFO hFO' wO.1 wO.2 ht (v ∘ Sum.inr) (v ∘ Sum.inr)
  have e : bil (fromBlocks 0 ((1/2:ℝ) • dE) ((1/2:ℝ) • dEᵀ) (-((1/2:ℝ) • (dO+dOᵀ)))) v v=
      bil dE (v ∘ Sum.inl) (v ∘ Sum.inr)-bil dO (v ∘ Sum.inr) (v ∘ Sum.inr) := by
    have z : bil (0 : Matrix I I ℝ) (v ∘ Sum.inl) (v ∘ Sum.inl)=0 := by simp [bil]
    rw [bil_fromBlocks,bil_smul,bil_smul,bil_transpose,show -((1/2:ℝ) • (dO+dOᵀ))=(-(1/2:ℝ)) • (dO+dOᵀ) by
      rw [neg_smul],bil_smul,bil_add,bil_transpose,z]
    ring
  rw [e]
  have b1 : |bil dE (v ∘ Sum.inl) (v ∘ Sum.inr)| ≤ L*R/(2*n)*F1*((1/2)*∑ l,(v ∘ Sum.inl) l^2+(1/2)*∑ l,(v ∘ Sum.inr) l^2)+
      c0*F1*((1/2)*∑ l,rhoF t R l*(v ∘ Sum.inl) l^2+(1/2)*∑ l,rhoF t R l*(v ∘ Sum.inr) l^2) := by
    simpa only [bil,dE,symK] using bE
  have b2 : |bil dO (v ∘ Sum.inr) (v ∘ Sum.inr)| ≤ L*R/(2*n)*F1*((1/2)*∑ l,(v ∘ Sum.inr) l^2+(1/2)*∑ l,(v ∘ Sum.inr) l^2)+
      c0*F1*((1/2)*∑ l,rhoF t R l*(v ∘ Sum.inr) l^2+(1/2)*∑ l,rhoF t R l*(v ∘ Sum.inr) l^2) := by
    simpa only [bil,dO,symK] using bO
  have ha : 0 ≤ L*R/(2*n)*F1 := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hFE (Classical.arbitrary I)); positivity
  have hb : 0 ≤ c0*F1 := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hFE (Classical.arbitrary I))
    have : 0 ≤ c0 := (abs_nonneg _).trans (hcE0 0); positivity
  have s1 : 0 ≤ ∑ l,(v ∘ Sum.inl) l^2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ l,rhoF t R l*(v ∘ Sum.inl) l^2 := sum_nonneg fun l _ => by
    have : 0 ≤ rhoF t R l := by unfold rhoF; positivity
    positivity
  have w1 : wsum (fun _ => 1) v=∑ l,(v ∘ Sum.inl) l^2+∑ l,(v ∘ Sum.inr) l^2 := by simp [wsum]
  have w2 : wsum (rhoF t R) v=∑ l,rhoF t R l*(v ∘ Sum.inl) l^2+∑ l,rhoF t R l*(v ∘ Sum.inr) l^2 := by simp [wsum]
  rw [w1,w2]
  refine (abs_sub _ _).trans ?_
  nlinarith [mul_nonneg ha s1,mul_nonneg hb s2]

/-- The energy-coordinate change `y ↦ (Uy_m,y_p)`. -/
def dmv (U : Matrix I I ℝ) (y : J → ℝ) : J → ℝ := fun b => ∑ c,(fromBlocks U 0 0 1 : Matrix J J ℝ) b c*y c

theorem bil_dm (U X : Matrix J J ℝ) (hU : Uᵀ=U) (y : J → ℝ) :
    bil (U*X*U) y y=bil X (fun b => ∑ c,U b c*y c) (fun b => ∑ c,U b c*y c) := by
  unfold bil
  rw [pair_right,pair_left]
  have : ∀ a,∑ c,U c a*y c=∑ c,U a c*y c := fun a => sum_congr rfl fun c _ => by
    rw [← transpose_apply U a c,hU]
  simp only [this]

theorem dmv_inl (U : Matrix I I ℝ) (y : J → ℝ) (l : I) : dmv U y (Sum.inl l)=∑ u,U l u*y (Sum.inl u) := by
  simp [dmv,Fintype.sum_sum_type]

theorem dmv_inr (U : Matrix I I ℝ) (y : J → ℝ) (l : I) : dmv U y (Sum.inr l)=y (Sum.inr l) := by
  simp [dmv,Fintype.sum_sum_type,Matrix.one_apply]

/-- **The weighted norms change by a bounded factor** under `y ↦ (Uy_m,y_p)`. -/
theorem wsum_dmv (U : Matrix I I ℝ) (ρ : I → ℝ) (hρ : ∀ l,0 ≤ ρ l) {A K : ℝ}
    (hA : ∀ l,∑ u,(abs (U l u)) ≤ A) (hK : ∀ u,∑ l,ρ l*(abs (U l u)) ≤ K*ρ u) (h1 : 1 ≤ A*K) (y : J → ℝ) :
    wsum ρ (dmv U y) ≤ A*K*wsum ρ y := by
  unfold wsum
  simp only [dmv_inl,dmv_inr]
  have := weight_conj U ρ hρ hA hK (y ∘ Sum.inl)
  have h2 : ∑ l,ρ l*y (Sum.inr l)^2 ≤ A*K*∑ l,ρ l*y (Sum.inr l)^2 := by
    have : 0 ≤ ∑ l,ρ l*y (Sum.inr l)^2 := sum_nonneg fun l _ => mul_nonneg (hρ l) (sq_nonneg _)
    nlinarith
  simp only [Function.comp] at this
  linarith

/-- **The periodized normal difference is the central difference of the periodized profile**,
away from the wrap (`2(R+1)<n+1`). -/
theorem wrap_ndiff {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*(R+1)<n+1) (d : I) :
    wrapP (ndiff f) d=wrapP f (d-normalUnit n M)-wrapP f (d+normalUnit n M) := by
  have key : ∀ (p q : ℤ) (y : Face M),(p=q ∨ ((R:ℤ)<(abs p) ∧ (R:ℤ)<(abs q))) → f p y=f q y := by
    intro p q y h
    rcases h with h|⟨h1,h2⟩
    · rw [h]
    · rw [hf _ _ h1,hf _ _ h2]
  have h1 : ((1 : Fin (n+1)).val)=1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hm := fin_sub_val d.1 1
  have hp : ((d.1+1 : Fin (n+1)).val)=(d.1.val+1)%(n+1) := by rw [Fin.val_add,h1]
  have hd := d.1.isLt
  simp only [wrapP,ndiff,normalUnit,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,sub_zero,add_zero]
  congr 1
  · refine key _ _ _ ?_
    rw [h1] at hm
    unfold crep
    split_ifs at hm ⊢ <;> first
      | (left; omega)
      | (right; constructor <;> rw [lt_abs] <;> omega)
  · refine key _ _ _ ?_
    unfold crep
    rw [hp]
    rcases Nat.lt_or_ge (d.1.val+1) (n+1) with h|h
    · rw [Nat.mod_eq_of_lt h]
      split_ifs <;> first
        | (left; push_cast; omega)
        | (right; constructor <;> rw [lt_abs] <;> push_cast <;> omega)
    · have : d.1.val=n := by omega
      rw [this,Nat.mod_self]
      split_ifs <;> first
        | (left; push_cast; omega)
        | (right; constructor <;> rw [lt_abs] <;> push_cast <;> omega)

/-- **Parity passes to the periodized profile** away from the wrap. -/
theorem wrap_neg {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*(R+1)<n+1) {σ : ℝ}
    (hs : ∀ p x,f (-p) (-x)=σ*f p x) (d : I) : wrapP f (-d)=σ*wrapP f d := by
  have hd := d.1.isLt
  have hv : ((-d.1 : Fin (n+1)).val)=(n+1-d.1.val)%(n+1) := Fin.coe_neg _
  simp only [wrapP,Prod.fst_neg,Prod.snd_neg]
  have c : crep (-d.1)=-crep d.1 ∨ ((R:ℤ)<(abs (crep (-d.1))) ∧ (R:ℤ)<(abs (crep d.1))) := by
    unfold crep
    rw [hv]
    rcases Nat.eq_zero_or_pos d.1.val with h|h
    · rw [h,Nat.sub_zero,Nat.mod_self]; left; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> first
        | (left; push_cast [show d.1.val ≤ n+1 by omega]; omega)
        | (right; constructor <;> rw [lt_abs] <;> push_cast [show d.1.val ≤ n+1 by omega] <;> omega)
  rcases c with c|⟨c1,c2⟩
  · rw [c,hs]
  · rw [hf _ _ c1,hf _ _ c2,mul_zero]

theorem perK_zero' : perK (n:=n) (M:=M) (fun _ => 0)=0 := by ext x y; simp [perK]

/-- **The readout `[v_s∂_xa_s]` of the even first-order term** (exact, frozen periodic lattice):
the polarization-diagonal half of the symmetric product of the position factor `c` with the
energy matrix of `⟨m,P p⟩`, `P` the periodized normal difference of the even profile `f`, is the
symmetric product of `c` with the multiplier `s∂_θΩ·Ω^2\hat f`. -/
theorem read_even {ν : ℝ} (hν : 0<ν) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*(R+1)<n+1)
    (hs : ∀ p x,f (-p) (-x)=f p x) (c : ℝ → ℝ) :
    let P := perK (wrapP (ndiff f))
    let F : Matrix J J ℝ := fromBlocks 0 ((1/2:ℝ) • (bareRoot ν n M*P)) ((1/2:ℝ) • (Pᵀ*bareRoot ν n M)) 0
    let G := (1/2:ℝ) • (posJ c*F+F*posJ c)
    let σ : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP f) β.1)
    (1/2:ℝ) • (G-rotS*G*rotS)=(1/2:ℝ) • (posJ c*polMat σ+polMat σ*posJ c) := by
  intro P F G σ
  rw [diag_half_sym]
  have hE : ∀ d : I,wrapP f (-d)=wrapP f d := fun d => by rw [wrap_neg hf hR (σ:=1) (by simpa using hs) d,one_mul]
  have h := first_polMat hν (wrapP f) (fun _ => 0) hE (fun _ => by simp) 1 0
  simp only at h
  have eP : perK (fun d : I => 1*(wrapP f (d-normalUnit n M)-wrapP f (d+normalUnit n M)))=P := by
    simp only [P]; congr 1; funext d; rw [one_mul,wrap_ndiff hf hR]
  have eO : perK (n:=n) (M:=M) (fun d : I => (0:ℝ)*((fun _ => (0:ℝ)) (d-normalUnit n M)-(fun _ => (0:ℝ)) (d+normalUnit n M)))=0 := by
    simp only [zero_mul]; exact perK_zero'
  rw [eP,eO] at h
  have eF : fromBlocks (0 : Matrix I I ℝ) ((1/2:ℝ) • (bareRoot ν n M*P)) ((1/2:ℝ) • (Pᵀ*bareRoot ν n M))
      (-((1/2:ℝ) • ((0 : Matrix I I ℝ)+(0 : Matrix I I ℝ)ᵀ)))=F := by simp [F]
  rw [eF] at h
  have eσ : (fun β : SlabGrid n M × Bool => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*((1:ℝ)*perHat (wrapP f) β.1)-
        Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*((0:ℝ)*perHat (fun _ => 0) β.1)))=σ := by
    funext β; simp [σ]
  rw [eσ] at h
  rw [h]

/-- **The readout of the odd first-order term** `-⟨p,Pp⟩` (exact, frozen periodic lattice): the
multiplier is `s∂_θΩ·(-isΩ\hat f)`. -/
theorem read_odd {ν : ℝ} (hν : 0<ν) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*(R+1)<n+1)
    (hs : ∀ p x,f (-p) (-x)=-f p x) (c : ℝ → ℝ) :
    let P := perK (wrapP (ndiff f))
    let F : Matrix J J ℝ := fromBlocks 0 0 0 (-((1/2:ℝ) • (P+Pᵀ)))
    let G := (1/2:ℝ) • (posJ c*F+F*posJ c)
    let σ : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP f) β.1))
    (1/2:ℝ) • (G-rotS*G*rotS)=(1/2:ℝ) • (posJ c*polMat σ+polMat σ*posJ c) := by
  intro P F G σ
  rw [diag_half_sym]
  have hO : ∀ d : I,wrapP f (-d)=-wrapP f d := fun d => by
    rw [wrap_neg hf hR (σ:=-1) (by simpa using hs) d]; ring
  have h := first_polMat hν (fun _ => 0) (wrapP f) (fun _ => rfl) hO 0 1
  simp only at h
  have eP : perK (fun d : I => 1*(wrapP f (d-normalUnit n M)-wrapP f (d+normalUnit n M)))=P := by
    simp only [P]; congr 1; funext d; rw [one_mul,wrap_ndiff hf hR]
  have eE : perK (n:=n) (M:=M) (fun d : I => (0:ℝ)*((fun _ => (0:ℝ)) (d-normalUnit n M)-(fun _ => (0:ℝ)) (d+normalUnit n M)))=0 := by
    simp only [zero_mul]; exact perK_zero'
  rw [eP,eE] at h
  have eF : fromBlocks (0 : Matrix I I ℝ) ((1/2:ℝ) • (bareRoot ν n M*0)) ((1/2:ℝ) • ((0 : Matrix I I ℝ)ᵀ*bareRoot ν n M))
      (-((1/2:ℝ) • (P+Pᵀ)))=F := by simp [F]
  rw [eF] at h
  have eσ : (fun β : SlabGrid n M × Bool => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*((0:ℝ)*perHat (fun _ => 0) β.1)-
        Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*((1:ℝ)*perHat (wrapP f) β.1)))=σ := by
    funext β; simp [σ]
  rw [eσ] at h
  rw [h]

/-- Layers whose periodic normal difference is at most `R'` have depths within `R'`. -/
theorem depth_crep {R' : ℕ} (l u : I) (h : (abs (crep (l-u).1)) ≤ (R':ℤ)) : depthR u ≤ depthR l+R' := by
  have hv := fin_sub_val l.1 u.1
  have hl := l.1.isLt; have hu := u.1.isLt
  unfold depthR
  have : min u.1.val (n-u.1.val) ≤ min l.1.val (n-l.1.val)+R' := by
    simp only [Prod.fst_sub] at h
    unfold crep at h
    split_ifs at hv h <;> rw [abs_le] at h <;> omega
  exact_mod_cast this

/-- **The `ρ_0`-weighted columns of a periodized kernel of normal range `R'`.** -/
theorem rho0_perK {R' : ℕ} {t : ℝ} (ht : 0<t) (g : I → ℝ) (hg : ∀ d : I,(R':ℤ)<(abs (crep d.1)) → g d=0)
    {A : ℝ} (hA : ∀ u : I,∑ l : I,(abs (perK g l u)) ≤ A) (u : I) :
    ∑ l,rho0 t l*(abs (perK g l u)) ≤ Real.exp (t/2*R')*A*rho0 t u := by
  have pt : ∀ l,rho0 t l*(abs (perK g l u)) ≤ Real.exp (t/2*R')*rho0 t u*(abs (perK g l u)) := by
    intro l
    by_cases h : (abs (crep (l-u).1)) ≤ (R':ℤ)
    · have hd := depth_crep l u h
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      unfold rho0
      have e1 : Real.exp (-(t/2)*depthR l) ≤ Real.exp (t/2*R')*Real.exp (-(t/2)*depthR u) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have : depthR u-R' ≤ depthR l := by linarith
        nlinarith
      have e2 : 1 ≤ Real.exp (t/2*R') := Real.one_le_exp (by positivity)
      have : (0:ℝ) ≤ 2/t := by positivity
      have : (0:ℝ) ≤ (n+1:ℝ)*Real.exp (-(t/2)*depthR u) := by positivity
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ n+1)
      nlinarith
    · rw [show perK g l u=g (l-u) from rfl,hg _ (not_le.mp h)]; simp
  calc _ ≤ ∑ l,Real.exp (t/2*R')*rho0 t u*(abs (perK g l u)) := sum_le_sum fun l _ => pt l
    _=Real.exp (t/2*R')*rho0 t u*∑ l,(abs (perK g l u)) := by rw [mul_sum]
    _ ≤ Real.exp (t/2*R')*rho0 t u*A := mul_le_mul_of_nonneg_left (hA u) (by
        have := rho0_nonneg ht u; positivity)
    _=_ := by ring

/-- **The commutator part of the energy-coordinate change** has form at most
`\frac14\frac LnQ_cAK\|w\|^2_{ρ_0}`. -/
theorem comm_part (U P : Matrix I I ℝ) (hUs : Uᵀ=U) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|U i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) {A K : ℝ} (hA : ∀ l,∑ u,(abs (P l u)) ≤ A)
    (hK : ∀ u,∑ l,rho0 t l*(abs (P l u)) ≤ K*rho0 t u) (h1 : 1 ≤ A*K) (w : J → ℝ) :
    |bil (fromBlocks 0 ((1/4:ℝ) • ((U*posMul c-posMul c*U)*P)) ((1/4:ℝ) • (Pᵀ*(posMul c*U-U*posMul c))) 0) w w| ≤
      (1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(A*K)*wsum (rho0 t) w := by
  have z : ∀ a b : I → ℝ,bil (0 : Matrix I I ℝ) a b=0 := fun a b => by simp [bil]
  have hT : (Pᵀ*(posMul (n:=n) (M:=M) c*U-U*posMul c))ᵀ=(U*posMul c-posMul c*U)*P := by
    rw [transpose_mul,transpose_transpose,transpose_sub,transpose_mul,transpose_mul,hUs,posMul_tr]
  rw [bil_fromBlocks,z,z,bil_smul,bil_smul,← bil_transpose (Pᵀ*_),hT]
  have b := posComm_mul_form U P hQ ht hW hL hc hA hK (w ∘ Sum.inl) (w ∘ Sum.inr)
  set Qc := L/n*(Q*(2*(1+1/(t/2)))^3)
  have hQc : 0 ≤ Qc := by positivity
  have e : 0+(1/4:ℝ)*bil ((U*posMul c-posMul c*U)*P) (w ∘ Sum.inl) (w ∘ Sum.inr)+
      (1/4:ℝ)*bil ((U*posMul c-posMul c*U)*P) (w ∘ Sum.inl) (w ∘ Sum.inr)+0=
      (1/2)*bil ((U*posMul c-posMul c*U)*P) (w ∘ Sum.inl) (w ∘ Sum.inr) := by ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have b' : |bil ((U*posMul c-posMul c*U)*P) (w ∘ Sum.inl) (w ∘ Sum.inr)| ≤
      Qc*((1/2)*∑ l,rho0 t l*(w ∘ Sum.inl) l^2+(1/2)*(A*K*∑ l,rho0 t l*(w ∘ Sum.inr) l^2)) := by
    simpa only [bil] using b
  have s1 : 0 ≤ ∑ l,rho0 t l*(w ∘ Sum.inl) l^2 := sum_nonneg fun l _ => mul_nonneg (rho0_nonneg ht l) (sq_nonneg _)
  have s2 : 0 ≤ ∑ l,rho0 t l*(w ∘ Sum.inr) l^2 := sum_nonneg fun l _ => mul_nonneg (rho0_nonneg ht l) (sq_nonneg _)
  have ww : wsum (rho0 t) w=∑ l,rho0 t l*(w ∘ Sum.inl) l^2+∑ l,rho0 t l*(w ∘ Sum.inr) l^2 := by simp [wsum]
  rw [ww]
  have : Qc*((1/2)*∑ l,rho0 t l*(w ∘ Sum.inl) l^2) ≤ Qc*((1/2)*(A*K*∑ l,rho0 t l*(w ∘ Sum.inl) l^2)) := by
    apply mul_le_mul_of_nonneg_left _ hQc; nlinarith
  nlinarith

/-- The polarization-diagonal half. -/
def dhalf (X : Matrix J J ℝ) : Matrix J J ℝ := (1/2:ℝ) • (X-rotS*X*rotS)

theorem dhalf_add (X Y : Matrix J J ℝ) : dhalf (n:=n) (M:=M) (X+Y)=dhalf X+dhalf Y := by
  simp only [dhalf,Matrix.mul_add,Matrix.add_mul]; module

theorem dm_odd (U X : Matrix I I ℝ) :
    (fromBlocks U 0 0 1 : Matrix J J ℝ)*fromBlocks 0 0 0 X*fromBlocks U 0 0 1=fromBlocks 0 0 0 X := by
  simp [fromBlocks_multiply]

theorem odd_sym (c : ℝ → ℝ) (P : Matrix I I ℝ) :
    let S := (1/2:ℝ) • (posMul (n:=n) (M:=M) c*P+P*posMul c)
    (fromBlocks 0 0 0 (-((1/2:ℝ) • (S+Sᵀ))) : Matrix J J ℝ)=
      (1/2:ℝ) • (posJ c*fromBlocks 0 0 0 (-((1/2:ℝ) • (P+Pᵀ)))+fromBlocks 0 0 0 (-((1/2:ℝ) • (P+Pᵀ)))*posJ c) := by
  intro S
  have hS : Sᵀ=(1/2:ℝ) • (Pᵀ*posMul c+posMul c*Pᵀ) := by
    simp only [S,transpose_smul,transpose_add,transpose_mul,posMul_tr]
  rw [hS]
  simp only [posJ,fromBlocks_multiply,fromBlocks_smul,fromBlocks_add,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    zero_add,smul_zero]
  congr 1
  simp only [S,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,smul_add,
    smul_neg,smul_smul]
  module

/-- **One-leg readout of the first-order term** (le:dir-transport, "the commutator of the latter
with `J` vanishes on the polarization diagonal, and `[X,isΩ]=-s∂_1Ω` gives the diagonal value
`v_s∂_xa_s`"; realization: "the two differ by `η_*`, because the kernels can be moved past position
multipliers"). The polarization-diagonal half of the energy-coordinate first-order matrix built from
midpoint kernels `E_{c_E}(ndiff f_E)` and `E_{c_O}(ndiff f_O)` is the sum of the two exact readouts
`[v_s∂_xa_s]` of `read_even` and `read_odd`, up to `O(R/n)` in `‖y‖^2`, the face weight `ρ_F` and
`O(1/n)` in the face weight `ρ_0`. -/
theorem read_leg {ν : ℝ} (hν : 0<ν) {R : ℕ} (hR : 2*(R+1)<n+1) {fE fO : ℤ → Face M → ℝ}
    (hfE : NRange R fE) (hfO : NRange R fO) (hsE : ∀ p x,fE (-p) (-x)=fE p x) (hsO : ∀ p x,fO (-p) (-x)=-fO p x)
    {cE cO : ℝ → ℝ} {L c0 F1 t : ℝ} (hL : 0 ≤ L) (ht : 0<t)
    (gE : GoodMid (n:=n) L c0 (R+1) F1 cE (ndiff fE)) (gO : GoodMid (n:=n) L c0 (R+1) F1 cO (ndiff fO))
    (wE : GoodWrap (n:=n) F1 (ndiff fE)) (wO : GoodWrap (n:=n) F1 (ndiff fO))
    {Q : ℝ} (hQ : 0 ≤ Q) (hU : ∀ i j,|bareRoot ν n M i j| ≤ Q*Real.exp (-t*torusSteps i j))
    {AU K1 KF : ℝ} (hAU : ∀ l,∑ u,(abs (bareRoot ν n M l u)) ≤ AU)
    (hK1 : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (bareRoot ν n M l u)) ≤ K1*(fun _ => (1:ℝ)) u)
    (hKF : ∀ u,∑ l,rhoF t (R+1) l*(abs (bareRoot ν n M l u)) ≤ KF*rhoF t (R+1) u)
    (h11 : 1 ≤ AU*K1) (h1F : 1 ≤ AU*KF)
    {AP KP : ℝ} (hAP : ∀ l,∑ u,(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ AP)
    (hKP : ∀ u,∑ l,rho0 t l*(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ KP*rho0 t u) (h1P : 1 ≤ AP*KP) (y : J → ℝ) :
    let mE := midK n cE (ndiff fE)
    let mO := midK n cO (ndiff fO)
    let A := Dm ν*fromBlocks 0 ((1/2:ℝ) • mE) ((1/2:ℝ) • mEᵀ) (-((1/2:ℝ) • (mO+mOᵀ)))*Dm (n:=n) (M:=M) ν
    let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
    let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1))
    |bil (dhalf A) y y-bil ((1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE)) y y-
        bil ((1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO)) y y| ≤
      (3/2)*(L*((R+1:ℕ):ℝ)/(2*n)*F1*(AU*K1)*wsum (fun _ => 1) y+c0*F1*(AU*KF)*wsum (rhoF t (R+1)) y)+
        (1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)*wsum (rho0 t) y := by
  intro mE mO A σE σO
  set U := bareRoot ν n M
  have hUs : Uᵀ=U := bare_root_symm hν
  set PE := perK (wrapP (ndiff fE))
  set PO := perK (wrapP (ndiff fO))
  set SE := symK (n:=n) (M:=M) cE (ndiff fE)
  set SO := symK (n:=n) (M:=M) cO (ndiff fO)
  set dE := mE-SE
  set dO := mO-SO
  set Δ : Matrix J J ℝ := fromBlocks 0 ((1/2:ℝ) • dE) ((1/2:ℝ) • dEᵀ) (-((1/2:ℝ) • (dO+dOᵀ)))
  set FE : Matrix J J ℝ := fromBlocks 0 ((1/2:ℝ) • (U*PE)) ((1/2:ℝ) • (PEᵀ*U)) 0
  set FO : Matrix J J ℝ := fromBlocks 0 0 0 (-((1/2:ℝ) • (PO+POᵀ)))
  set CE : Matrix J J ℝ := fromBlocks 0 ((1/4:ℝ) • ((U*posMul cE-posMul cE*U)*PE))
    ((1/4:ℝ) • (PEᵀ*(posMul cE*U-U*posMul cE))) 0
  set D : Matrix J J ℝ := fromBlocks U 0 0 1
  -- the matrix decomposition
  have hsplit : fromBlocks 0 ((1/2:ℝ) • mE) ((1/2:ℝ) • mEᵀ) (-((1/2:ℝ) • (mO+mOᵀ)))=
      Δ+fromBlocks 0 ((1/2:ℝ) • SE) ((1/2:ℝ) • SEᵀ) 0+fromBlocks 0 0 0 (-((1/2:ℝ) • (SO+SOᵀ))) := by
    simp only [Δ,dE,dO,fromBlocks_add,transpose_sub]
    congr 1 <;> module
  have hA : A=D*Δ*D+((1/2:ℝ) • (posJ cE*FE+FE*posJ cE)+CE)+(1/2:ℝ) • (posJ cO*FO+FO*posJ cO) := by
    have e1 := energy_sym (n:=n) (M:=M) U PE cE
    have e2 := odd_sym (n:=n) (M:=M) cO PO
    simp only at e1 e2
    have eD : Dm (n:=n) (M:=M) ν=D := rfl
    simp only [A,eD,hsplit,Matrix.mul_add,Matrix.add_mul]
    rw [dm_odd]
    have q1 : (1/2:ℝ) • (posMul cE*PE+PE*posMul cE)=SE := rfl
    have q2 : (1/2:ℝ) • (posMul cO*PO+PO*posMul cO)=SO := rfl
    rw [q1] at e1; rw [q2] at e2
    rw [e1,e2]
  have rE := read_even (n:=n) (M:=M) hν hfE hR hsE cE
  have rO := read_odd (n:=n) (M:=M) hν hfO hR hsO cO
  simp only at rE rO
  have rE' : dhalf ((1/2:ℝ) • (posJ cE*FE+FE*posJ cE))=(1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE) := rE
  have rO' : dhalf ((1/2:ℝ) • (posJ cO*FO+FO*posJ cO))=(1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO) := rO
  rw [hA,dhalf_add,dhalf_add,dhalf_add,rE',rO',bil_add,bil_add,bil_add]
  -- the two error bounds
  have hD : Dᵀ=D := by simp only [D,fromBlocks_transpose,hUs,transpose_zero,transpose_one]
  have ha : 0 ≤ L*((R+1:ℕ):ℝ)/(2*n)*F1 := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (gE.2.2.2.1 (Classical.arbitrary I)); positivity
  have hb : 0 ≤ c0*F1 := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (gE.2.2.2.1 (Classical.arbitrary I))
    have : 0 ≤ c0 := (abs_nonneg _).trans (gE.2.1 0); positivity
  set Ψ1 : (J → ℝ) → ℝ := fun w => (3/2)*(L*((R+1:ℕ):ℝ)/(2*n)*F1*(AU*K1)*wsum (fun _ => 1) w+
    c0*F1*(AU*KF)*wsum (rhoF t (R+1)) w)
  have b1 : ∀ w,|bil (D*Δ*D) w w| ≤ Ψ1 w := by
    intro w
    rw [bil_dm D Δ hD w]
    have p := phys_dev (n:=n) (M:=M) hL hR ht gE gO wE wO (dmv U w)
    simp only at p
    have q1 := wsum_dmv U (fun _ => (1:ℝ)) (fun _ => zero_le_one) hAU hK1 h11 w
    have q2 := wsum_dmv U (rhoF t (R+1)) (fun l => by unfold rhoF; positivity) hAU hKF h1F w
    have e : (fun b => ∑ c,D b c*w c)=dmv U w := rfl
    rw [e]
    refine p.trans ?_
    simp only [Ψ1]
    have := mul_le_mul_of_nonneg_left q1 ha
    have := mul_le_mul_of_nonneg_left q2 hb
    nlinarith
  have d1 := diag_dev (D*Δ*D) Ψ1 b1 y (by simp only [Ψ1,wsum_rotR])
  set Ψ2 : (J → ℝ) → ℝ := fun w => (1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)*wsum (rho0 t) w
  have b2 : ∀ w,|bil CE w w| ≤ Ψ2 w := fun w => comm_part U PE hUs hQ ht hU hL gE.1 hAP hKP h1P w
  have d2 := diag_dev CE Ψ2 b2 y (by simp only [Ψ2,wsum_rotR])
  have e : bil (dhalf (D*Δ*D)) y y+(bil ((1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE)) y y+bil (dhalf CE) y y)+
      bil ((1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO)) y y-
      bil ((1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE)) y y-
      bil ((1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO)) y y=bil (dhalf (D*Δ*D)) y y+bil (dhalf CE) y y := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  exact add_le_add d1 d2

/-- The face constant of `face_form`. -/
def faceC (s : ℝ) : ℝ := 4*(1+1/s)*(2*(1+1/s))^2

theorem face_row {s : ℝ} (hs : 0<s) (x : I) :
    ∑ y : I,Real.exp (-s*faceDist x y) ≤ Real.exp (-s*faceDepth x)*faceC s := by
  simp only [faceDist_exp,mul_assoc,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Fintype.sum_prod_type]
  simp only [faceDepth]
  calc ∑ h : Fin (n+1),∑ w : Face M,Real.exp (-s*(min h.val (n-h.val):ℕ))*
        (Real.exp (-s*((w.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((w.2-x.2.2).valMinAbs.natAbs:ℕ)))
      =∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ))*∑ w : Face M,
        Real.exp (-s*((w.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((w.2-x.2.2).valMinAbs.natAbs:ℕ)) := by
        simp only [mul_sum]
    _ ≤ ∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ))*(2*(1+1/s))^2 :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (trans_sum hs x) (Real.exp_pos _).le
    _ ≤ _ := by rw [← sum_mul,faceC]; exact mul_le_mul_of_nonneg_right (depth_sum hs) (by positivity)

theorem face_col {s : ℝ} (hs : 0<s) (y : I) :
    ∑ x : I,Real.exp (-s*faceDist x y) ≤ Real.exp (-s*faceDepth y)*faceC s := by
  have e : ∀ x : I,Real.exp (-s*faceDist x y)=Real.exp (-s*faceDepth y)*(Real.exp (-s*faceDepth x)*
      (Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ)))) := by
    intro x; rw [faceDist_exp]; ring
  simp only [e,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Fintype.sum_prod_type]
  simp only [faceDepth]
  calc ∑ h : Fin (n+1),∑ w : Face M,Real.exp (-s*(min h.val (n-h.val):ℕ))*
        (Real.exp (-s*((y.2.1-w.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-w.2).valMinAbs.natAbs:ℕ)))
      =∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ))*∑ w : Face M,
        Real.exp (-s*((y.2.1-w.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-w.2).valMinAbs.natAbs:ℕ)) := by
        simp only [mul_sum]
    _ ≤ ∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ))*(2*(1+1/s))^2 :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (trans_sum' hs y) (Real.exp_pos _).le
    _ ≤ _ := by rw [← sum_mul,faceC]; exact mul_le_mul_of_nonneg_right (depth_sum hs) (by positivity)

/-- **A face-localized matrix has a face-weighted form on both sides** (realization, "the slab
changed as in Lemma le:gr-loc, at the cost of the face band"): if `|X(x,y)|≤Le^{-s\,d_F(x,y)}` then
`|⟨a,Xb⟩|≤\frac{LC_s}2(\|a\|^2_{e^{-sd}}+\|b\|^2_{e^{-sd}})`. -/
theorem face_form (X : Matrix I I ℝ) {L s : ℝ} (hs : 0<s) (hL : 0 ≤ L)
    (hX : ∀ x y,|X x y| ≤ L*Real.exp (-s*faceDist x y)) (a b : I → ℝ) :
    |bil X a b| ≤ L*faceC s*((1/2)*∑ x,Real.exp (-s*faceDepth x)*a x^2+(1/2)*∑ y,Real.exp (-s*faceDepth y)*b y^2) := by
  have row : ∀ x,∑ y,(abs (X x y)) ≤ L*faceC s*Real.exp (-s*faceDepth x) := fun x => by
    calc _ ≤ ∑ y,L*Real.exp (-s*faceDist x y) := sum_le_sum fun y _ => hX x y
      _=L*∑ y,Real.exp (-s*faceDist x y) := by rw [mul_sum]
      _ ≤ L*(Real.exp (-s*faceDepth x)*faceC s) := mul_le_mul_of_nonneg_left (face_row hs x) hL
      _=_ := by ring
  have col : ∀ y,∑ x,(abs (X x y)) ≤ L*faceC s*Real.exp (-s*faceDepth y) := fun y => by
    calc _ ≤ ∑ x,L*Real.exp (-s*faceDist x y) := sum_le_sum fun x _ => hX x y
      _=L*∑ x,Real.exp (-s*faceDist x y) := by rw [mul_sum]
      _ ≤ L*(Real.exp (-s*faceDepth y)*faceC s) := mul_le_mul_of_nonneg_left (face_col hs y) hL
      _=_ := by ring
  have w := wschur_le (fun x y => (abs (X x y))) (fun _ _ => abs_nonneg _) _ _ row col a b
  calc |bil X a b| ≤ ∑ x,∑ y,(abs (X x y))*(abs (a x))*(abs (b y)) := by
        unfold bil
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun y _ => le_of_eq ?_))
        rw [abs_mul,abs_mul]; ring
    _ ≤ _ := w
    _=_ := by
        have e1 : ∑ x,L*faceC s*Real.exp (-s*faceDepth x)*a x^2=L*faceC s*∑ x,Real.exp (-s*faceDepth x)*a x^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have e2 : ∑ y,L*faceC s*Real.exp (-s*faceDepth y)*b y^2=L*faceC s*∑ y,Real.exp (-s*faceDepth y)*b y^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e1,e2]; ring

section
open scoped Matrix.Norms.L2Operator

/-- **Operator-norm bound of a form**: `|⟨a,Xb⟩|≤‖X‖\frac12(\|a\|^2+\|b\|^2)`. -/
theorem opn_bil (X : Matrix I I ℝ) (a b : I → ℝ) :
    |bil X a b| ≤ ‖X‖*((1/2)*∑ x,a x^2+(1/2)*∑ x,b x^2) := by
  have e : bil X a b=a ⬝ᵥ (X *ᵥ b) := by
    simp only [bil,dotProduct,mulVec,mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have cs := abs_real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ I) (WithLp.toLp 2 (X *ᵥ b))
  have hi : inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ I) (WithLp.toLp 2 (X *ᵥ b))=a ⬝ᵥ (X *ᵥ b) := by
    simp only [PiLp.inner_apply,dotProduct]
    exact sum_congr rfl fun x _ => by rw [real_inner_eq_re_inner]; simp [mul_comm]
  rw [hi] at cs
  have hx : FiniteMin.en (X *ᵥ b) ≤ ‖X‖*FiniteMin.en b := by
    have := X.l2_opNorm_mulVec (WithLp.toLp 2 b)
    simpa [FiniteMin.en] using this
  have ha := FiniteMin.en_sq a
  have hb := FiniteMin.en_sq b
  have na : 0 ≤ FiniteMin.en a := norm_nonneg _
  have nb : 0 ≤ FiniteMin.en b := norm_nonneg _
  have nX : 0 ≤ ‖X‖ := norm_nonneg _
  rw [e]
  have s1 : a ⬝ᵥ a=∑ x,a x^2 := by simp [dotProduct,sq]
  have s2 : b ⬝ᵥ b=∑ x,b x^2 := by simp [dotProduct,sq]
  calc |a ⬝ᵥ (X *ᵥ b)| ≤ FiniteMin.en a*FiniteMin.en (X *ᵥ b) := cs
    _ ≤ FiniteMin.en a*(‖X‖*FiniteMin.en b) := mul_le_mul_of_nonneg_left hx na
    _ ≤ ‖X‖*((1/2)*FiniteMin.en a^2+(1/2)*FiniteMin.en b^2) := by
        nlinarith [sq_nonneg (FiniteMin.en a-FiniteMin.en b),mul_nonneg nX (sq_nonneg (FiniteMin.en a-FiniteMin.en b))]
    _=_ := by rw [ha,hb,s1,s2]

end

theorem phys_form (P Q : Matrix I I ℝ) (v : J → ℝ) :
    bil (fromBlocks 0 ((1/2:ℝ) • P) ((1/2:ℝ) • Pᵀ) (-((1/2:ℝ) • (Q+Qᵀ)))) v v=
      bil P (v ∘ Sum.inl) (v ∘ Sum.inr)-bil Q (v ∘ Sum.inr) (v ∘ Sum.inr) := by
  have z : bil (0 : Matrix I I ℝ) (v ∘ Sum.inl) (v ∘ Sum.inl)=0 := by simp [bil]
  rw [bil_fromBlocks,bil_smul,bil_smul,bil_transpose,show -((1/2:ℝ) • (Q+Qᵀ))=(-(1/2:ℝ)) • (Q+Qᵀ) by
    rw [neg_smul],bil_smul,bil_add,bil_transpose,z]
  ring

/-- **Changing the root in the energy coordinates**: only the cross term moves,
`⟨(U-U')y_m,Py_p⟩`. -/
theorem root_swap_eq (U U' P Q : Matrix I I ℝ) (hU : Uᵀ=U) (hU' : U'ᵀ=U') (y : J → ℝ) :
    bil (fromBlocks 0 ((1/2:ℝ) • P) ((1/2:ℝ) • Pᵀ) (-((1/2:ℝ) • (Q+Qᵀ)))) (dmv U y) (dmv U y)-
      bil (fromBlocks 0 ((1/2:ℝ) • P) ((1/2:ℝ) • Pᵀ) (-((1/2:ℝ) • (Q+Qᵀ)))) (dmv U' y) (dmv U' y)=
      bil (U-U') (y ∘ Sum.inl) (fun x => ∑ u,P x u*y (Sum.inr u)) := by
  rw [phys_form,phys_form]
  have e1 : ∀ V : Matrix I I ℝ,(dmv V y ∘ Sum.inl)=fun l => ∑ u,V l u*y (Sum.inl u) := fun V => by
    funext l; simp [Function.comp,dmv_inl]
  have e2 : ∀ V : Matrix I I ℝ,(dmv V y ∘ Sum.inr)=y ∘ Sum.inr := fun V => by
    funext l; simp [Function.comp,dmv_inr]
  rw [e1,e1,e2,e2]
  simp only [bil,sub_apply,Function.comp]
  have : ∀ (V : Matrix I I ℝ),Vᵀ=V → ∑ a,∑ b,(∑ u,V a u*y (Sum.inl u))*P a b*y (Sum.inr b)=
      ∑ a,∑ b,y (Sum.inl a)*V a b*(∑ u,P b u*y (Sum.inr u)) := by
    intro V hV
    simp only [sum_mul,mul_sum]
    calc _=∑ a,∑ u,∑ b,V a u*y (Sum.inl u)*P a b*y (Sum.inr b) := sum_congr rfl fun a _ => sum_comm
      _=∑ u,∑ a,∑ b,V a u*y (Sum.inl u)*P a b*y (Sum.inr b) := sum_comm
      _=_ := sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
          rw [← transpose_apply V a u,hV]; ring
  rw [this U hU,this U' hU']
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

section
open scoped Matrix.Norms.L2Operator

/-- **The cost of changing the root** (realization: "the slab changed as in Lemma le:gr-loc, at
the cost of the face band and of `O(ε)`"): with `‖U-U_1‖≤e` and `U_1-U'` face-localized, the cross
term is at most `\frac{eAK_1}2\|y\|^2+\frac{LC_sAK_ρ}2\|y\|^2_{e^{-sd}}`. -/
theorem root_swap_bound (U U1 U' P : Matrix I I ℝ) {e L s : ℝ} (hs : 0<s) (hL : 0 ≤ L) (he : ‖U-U1‖ ≤ e)
    (hX : ∀ x y,|(U1-U') x y| ≤ L*Real.exp (-s*faceDist x y)) {A K1 Kρ : ℝ}
    (hA : ∀ l,∑ u,(abs (P l u)) ≤ A) (hK1 : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (P l u)) ≤ K1*(fun _ => (1:ℝ)) u)
    (hKρ : ∀ u,∑ l,Real.exp (-s*faceDepth l)*(abs (P l u)) ≤ Kρ*Real.exp (-s*faceDepth u))
    (h1 : 1 ≤ A*K1) (h2 : 1 ≤ A*Kρ) (y : J → ℝ) :
    |bil (U-U') (y ∘ Sum.inl) (fun x => ∑ u,P x u*y (Sum.inr u))| ≤
      e*(A*K1)/2*wsum (fun _ => 1) y+L*faceC s*(A*Kρ)/2*wsum (fun x => Real.exp (-s*faceDepth x)) y := by
  set w : I → ℝ := fun x => ∑ u,P x u*y (Sum.inr u)
  have split : bil (U-U') (y ∘ Sum.inl) w=bil (U-U1) (y ∘ Sum.inl) w+bil (U1-U') (y ∘ Sum.inl) w := by
    rw [← bil_add]; congr 1; abel
  rw [split]
  have b1 := opn_bil (U-U1) (y ∘ Sum.inl) w
  have b2 := face_form (U1-U') hs hL hX (y ∘ Sum.inl) w
  have c1 := weight_conj P (fun _ => (1:ℝ)) (fun _ => zero_le_one) hA hK1 (y ∘ Sum.inr)
  have c2 := weight_conj P (fun x => Real.exp (-s*faceDepth x)) (fun _ => (Real.exp_pos _).le) hA hKρ (y ∘ Sum.inr)
  simp only [one_mul,Function.comp] at c1 c2 b1 b2
  have e0 : 0 ≤ e := (norm_nonneg _).trans he
  have hC : 0 ≤ L*faceC s := by unfold faceC; positivity
  have s1 : 0 ≤ ∑ l,y (Sum.inl l)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ l,Real.exp (-s*faceDepth l)*y (Sum.inl l)^2 := sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have s3 : 0 ≤ ∑ l,y (Sum.inr l)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have s4 : 0 ≤ ∑ l,Real.exp (-s*faceDepth l)*y (Sum.inr l)^2 := sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have w1 : wsum (fun _ => 1) y=∑ l,y (Sum.inl l)^2+∑ l,y (Sum.inr l)^2 := by simp [wsum]
  have w2 : wsum (fun x => Real.exp (-s*faceDepth x)) y=∑ l,Real.exp (-s*faceDepth l)*y (Sum.inl l)^2+
      ∑ l,Real.exp (-s*faceDepth l)*y (Sum.inr l)^2 := by simp [wsum]
  rw [w1,w2]
  have t1 : ‖U-U1‖*((1/2)*∑ x,y (Sum.inl x)^2+(1/2)*∑ x,w x^2) ≤ e*(A*K1)/2*(∑ l,y (Sum.inl l)^2+∑ l,y (Sum.inr l)^2) := by
    have : (1/2)*∑ x,y (Sum.inl x)^2+(1/2)*∑ x,w x^2 ≤ (A*K1)/2*(∑ l,y (Sum.inl l)^2+∑ l,y (Sum.inr l)^2) := by
      simp only [w]; nlinarith
    calc _ ≤ e*((1/2)*∑ x,y (Sum.inl x)^2+(1/2)*∑ x,w x^2) :=
          mul_le_mul_of_nonneg_right he (by have : 0 ≤ ∑ x,w x^2 := sum_nonneg fun _ _ => sq_nonneg _; positivity)
      _ ≤ e*((A*K1)/2*(∑ l,y (Sum.inl l)^2+∑ l,y (Sum.inr l)^2)) := mul_le_mul_of_nonneg_left this e0
      _=_ := by ring
  have t2 : L*faceC s*((1/2)*∑ x,Real.exp (-s*faceDepth x)*y (Sum.inl x)^2+(1/2)*∑ x,Real.exp (-s*faceDepth x)*w x^2) ≤
      L*faceC s*(A*Kρ)/2*(∑ l,Real.exp (-s*faceDepth l)*y (Sum.inl l)^2+∑ l,Real.exp (-s*faceDepth l)*y (Sum.inr l)^2) := by
    have : (1/2)*∑ x,Real.exp (-s*faceDepth x)*y (Sum.inl x)^2+(1/2)*∑ x,Real.exp (-s*faceDepth x)*w x^2 ≤
        (A*Kρ)/2*(∑ l,Real.exp (-s*faceDepth l)*y (Sum.inl l)^2+∑ l,Real.exp (-s*faceDepth l)*y (Sum.inr l)^2) := by
      simp only [w]; nlinarith
    calc _ ≤ L*faceC s*((A*Kρ)/2*(∑ l,Real.exp (-s*faceDepth l)*y (Sum.inl l)^2+
          ∑ l,Real.exp (-s*faceDepth l)*y (Sum.inr l)^2)) := mul_le_mul_of_nonneg_left this hC
      _=_ := by ring
  refine (abs_add_le _ _).trans ?_
  linarith

end

theorem bil_dot {X : Type*} [Fintype X] (A : Matrix X X ℝ) (a b : X → ℝ) : bil A a b=a ⬝ᵥ (A *ᵥ b) := by
  simp only [bil,dotProduct,mulVec,mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **`n·D_B` of the realization in energy coordinates** (le:dir-transport, "differentiate the
realization with `B_1`"): `n·2⟨B_1y,A_ay⟩` is the form of the first-order matrix with blocks
`n[K,E]`, `n[K,O]` at `(Um,p)`, minus the friction terms. -/
theorem deriv_bil {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hE : Eᵀ=E) (hO : Oᵀ=-O) (y : J → ℝ) :
    (n:ℝ)*(2*(((energyDriftMatrix U)ᵀ *ᵥ y) ⬝ᵥ (realMat U E O *ᵥ y)))=
      bil (fromBlocks 0 ((1/2:ℝ) • ((n:ℝ) • (U*U*E-E*(U*U)))) ((1/2:ℝ) • ((n:ℝ) • (U*U*E-E*(U*U)))ᵀ)
          (-((1/2:ℝ) • ((n:ℝ) • (U*U*O-O*(U*U))+((n:ℝ) • (U*U*O-O*(U*U)))ᵀ)))) (dmv U y) (dmv U y)-
        (n:ℝ)*(2*((fun i => y (Sum.inr i)) ⬝ᵥ (((1/2:ℝ) • (U*U*E+E*(U*U))) *ᵥ
          (diagonal friction *ᵥ fun i => y (Sum.inr i))))+
          2*((U *ᵥ fun i => y (Sum.inl i)) ⬝ᵥ (O *ᵥ (diagonal friction *ᵥ fun i => y (Sum.inr i))))) := by
  rw [realMat_deriv hU hE hO,phys_form,bil_smul,bil_smul,bil_dot,bil_dot]
  have e1 : (dmv U y ∘ Sum.inl)=U *ᵥ fun i => y (Sum.inl i) := by
    funext l; simp [Function.comp,dmv_inl,mulVec,dotProduct]
  have e2 : (dmv U y ∘ Sum.inr)=fun i => y (Sum.inr i) := by
    funext l; simp [Function.comp,dmv_inr]
  rw [e1,e2]; ring

/-- The face-band indicator of depth `D` (the paper's `E_D`). -/
def bandW (D : ℕ) (l : I) : ℝ := if depthR l ≤ (D:ℝ) then 1 else 0

theorem bandW_nonneg (D : ℕ) (l : I) : 0 ≤ bandW D l := by unfold bandW; split_ifs <;> norm_num

/-- **A matrix confined to the face band has a band-norm form**:
`|⟨x,Xz⟩|≤C_r(\frac12\|E_Dx\|^2+\frac12\|E_Dz\|^2)`. -/
theorem band_form (X : Matrix I I ℝ) (D : ℕ) (hsupp : ∀ l l',X l l' ≠ 0 → depthR l ≤ (D:ℝ) ∧ depthR l' ≤ (D:ℝ))
    {Cr : ℝ} (hrow : ∀ l,∑ l',(abs (X l l')) ≤ Cr) (hcol : ∀ l',∑ l,(abs (X l l')) ≤ Cr) (x z : I → ℝ) :
    |bil X x z| ≤ Cr*((1/2)*∑ l,bandW D l*x l^2+(1/2)*∑ l,bandW D l*z l^2) := by
  have row : ∀ l,∑ l',(abs (X l l')) ≤ Cr*bandW D l := by
    intro l
    unfold bandW; split_ifs with h
    · rw [mul_one]; exact hrow l
    · rw [mul_zero]
      refine le_of_eq (sum_eq_zero fun l' _ => ?_)
      by_contra hc
      exact h (hsupp l l' (fun h0 => hc (by rw [h0,abs_zero]))).1
  have col : ∀ l',∑ l,(abs (X l l')) ≤ Cr*bandW D l' := by
    intro l'
    unfold bandW; split_ifs with h
    · rw [mul_one]; exact hcol l'
    · rw [mul_zero]
      refine le_of_eq (sum_eq_zero fun l _ => ?_)
      by_contra hc
      exact h (hsupp l l' (fun h0 => hc (by rw [h0,abs_zero]))).2
  have w := wschur_le (fun l l' => (abs (X l l'))) (fun _ _ => abs_nonneg _) _ _ row col x z
  calc |bil X x z| ≤ ∑ l,∑ l',(abs (X l l'))*(abs (x l))*(abs (z l')) := by
        unfold bil
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun l' _ => le_of_eq ?_))
        rw [abs_mul,abs_mul]; ring
    _ ≤ _ := w
    _=_ := by
        have e1 : ∑ l,Cr*bandW D l*x l^2=Cr*∑ l,bandW D l*x l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have e2 : ∑ l,Cr*bandW D l*z l^2=Cr*∑ l,bandW D l*z l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e1,e2]; ring

/-- The potential tail `n·3ε(v_l-v_{l'})E(l,l')`. -/
def tailM (ε : ℝ) (v : Field n M) (E : Matrix I I ℝ) : Matrix I I ℝ := fun l l' => (n:ℝ)*(3*ε*(v l-v l')*E l l')

/-- The first-order remainder `n([K,E]-tail)-E_{gc'}(ndiff f)`. -/
def firstDif (ν g ε : ℝ) (v : Field n M) (c c1 : ℝ → ℝ) (f : ℤ → Face M → ℝ) : Matrix I I ℝ := fun l l' =>
  (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
    3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l'

theorem first_split (ν g ε : ℝ) (v : Field n M) (c c1 : ℝ → ℝ) (f : ℤ → Face M → ℝ) :
    (n:ℝ) • (hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v)=
      midK n (fun y => g*c1 y) (ndiff f)+tailM ε v (midK n c f)+
        (Matrix.of fun l l' => if bothInt l l' then firstDif ν g ε v c c1 f l l' else 0)+
        (Matrix.of fun l l' => if bothInt l l' then 0 else firstDif ν g ε v c c1 f l l') := by
  ext l l'
  simp only [smul_apply,add_apply,tailM,firstDif,smul_eq_mul,Matrix.of_apply]
  split_ifs <;> ring

/-- **The first-order expansion of the energy-coordinate form** (le:dir-transport, "expand the
midpoint coefficients to first order in `1/n`"; "terms confined to a fixed face band"): with the
row and column sums of the remainder at most `C_r`, the form of `(n[K,E],n[K,O])` is that of the
midpoint kernels `E_{gc'}(ndiff f)` plus the potential tails, up to `\frac32\frac{gB}{2n}F_1\|v\|^2`
in the interior and `\frac32C_r\|E_{R+1}v\|^2` in the face band. -/
theorem expand_form (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) {R : ℕ} {B F1 Cr : ℝ}
    {cE cE1 cE2 cO cO1 cO2 : ℝ → ℝ} {fE fO : ℤ → Face M → ℝ} (hfE : NRange R fE) (hfO : NRange R fO)
    (hcE : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE (cE1 x) x) (hcE1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE1 (cE2 x) x)
    (hBE : ∀ x ∈ Set.Icc (0:ℝ) 1,|cE2 x| ≤ B)
    (hcO : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO (cO1 x) x) (hcO1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO1 (cO2 x) x)
    (hBO : ∀ x ∈ Set.Icc (0:ℝ) 1,|cO2 x| ≤ B)
    (hFE : ∀ l : I,∑ l' : I,(abs (ndiff fE ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hFE' : ∀ l' : I,∑ l : I,(abs (ndiff fE ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hFO : ∀ l : I,∑ l' : I,(abs (ndiff fO ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hFO' : ∀ l' : I,∑ l : I,(abs (ndiff fO ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hrE : ∀ l,∑ l',(abs (firstDif ν g ε v cE cE1 fE l l')) ≤ Cr) (hcE' : ∀ l',∑ l,(abs (firstDif ν g ε v cE cE1 fE l l')) ≤ Cr)
    (hrO : ∀ l,∑ l',(abs (firstDif ν g ε v cO cO1 fO l l')) ≤ Cr) (hcO' : ∀ l',∑ l,(abs (firstDif ν g ε v cO cO1 fO l l')) ≤ Cr)
    (w : J → ℝ) :
    let K := hartreeMatrix ν g ε v
    let PE := (n:ℝ) • (K*midK n cE fE-midK n cE fE*K)
    let PO := (n:ℝ) • (K*midK n cO fO-midK n cO fO*K)
    let mE := midK n (fun y => g*cE1 y) (ndiff fE)
    let mO := midK n (fun y => g*cO1 y) (ndiff fO)
    let TE := tailM ε v (midK n cE fE)
    let TO := tailM ε v (midK n cO fO)
    |bil (fromBlocks 0 ((1/2:ℝ) • PE) ((1/2:ℝ) • PEᵀ) (-((1/2:ℝ) • (PO+POᵀ)))) w w-
        bil (fromBlocks 0 ((1/2:ℝ) • mE) ((1/2:ℝ) • mEᵀ) (-((1/2:ℝ) • (mO+mOᵀ)))) w w-
        bil (fromBlocks 0 ((1/2:ℝ) • TE) ((1/2:ℝ) • TEᵀ) (-((1/2:ℝ) • (TO+TOᵀ)))) w w| ≤
      (3/2)*(g*B/(2*n)*F1)*wsum (fun _ => 1) w+(3/2)*Cr*wsum (bandW (R+1)) w := by
  intro K PE PO mE mO TE TO
  rw [phys_form,phys_form,phys_form]
  set IE : Matrix I I ℝ := Matrix.of fun l l' => if bothInt l l' then firstDif ν g ε v cE cE1 fE l l' else 0
  set FE : Matrix I I ℝ := Matrix.of fun l l' => if bothInt l l' then 0 else firstDif ν g ε v cE cE1 fE l l'
  set IO : Matrix I I ℝ := Matrix.of fun l l' => if bothInt l l' then firstDif ν g ε v cO cO1 fO l l' else 0
  set FO : Matrix I I ℝ := Matrix.of fun l l' => if bothInt l l' then 0 else firstDif ν g ε v cO cO1 fO l l'
  have sE : PE=mE+TE+IE+FE := first_split ν g ε v cE cE1 fE
  have sO : PO=mO+TO+IO+FO := first_split ν g ε v cO cO1 fO
  rw [sE,sO]
  simp only [bil_add]
  set x := w ∘ Sum.inl
  set z := w ∘ Sum.inr
  have e : bil mE x z+bil TE x z+bil IE x z+bil FE x z-(bil mO z z+bil TO z z+bil IO z z+bil FO z z)-
      (bil mE x z-bil mO z z)-(bil TE x z-bil TO z z)=(bil IE x z-bil IO z z)+(bil FE x z-bil FO z z) := by ring
  rw [e]
  have i1 : |bil IE x z| ≤ g*B/(2*n)*F1*((1/2)*∑ l,x l^2+(1/2)*∑ l,z l^2) := by
    simpa only [bil,IE,firstDif,Matrix.of_apply] using first_form ν g ε hg v hcE hcE1 hBE fE hFE hFE' x z
  have i2 : |bil IO z z| ≤ g*B/(2*n)*F1*((1/2)*∑ l,z l^2+(1/2)*∑ l,z l^2) := by
    simpa only [bil,IO,firstDif,Matrix.of_apply] using first_form ν g ε hg v hcO hcO1 hBO fO hFO hFO' z z
  have suppE : ∀ l l',FE l l' ≠ 0 → depthR l ≤ ((R+1:ℕ):ℝ) ∧ depthR l' ≤ ((R+1:ℕ):ℝ) := by
    intro l l' h
    simp only [FE,Matrix.of_apply] at h
    split_ifs at h with hb
    · exact absurd rfl h
    · exact first_face ν g ε v hfE cE cE1 l l' hb h
  have suppO : ∀ l l',FO l l' ≠ 0 → depthR l ≤ ((R+1:ℕ):ℝ) ∧ depthR l' ≤ ((R+1:ℕ):ℝ) := by
    intro l l' h
    simp only [FO,Matrix.of_apply] at h
    split_ifs at h with hb
    · exact absurd rfl h
    · exact first_face ν g ε v hfO cO cO1 l l' hb h
  have rowF : ∀ (X : Matrix I I ℝ),(∀ l l',(abs (X l l')) ≤ (abs (firstDif ν g ε v cE cE1 fE l l'))) → ∀ l,∑ l',(abs (X l l')) ≤ Cr :=
    fun X hX l => (sum_le_sum fun l' _ => hX l l').trans (hrE l)
  have b1 := band_form FE (R+1) suppE
    (fun l => (sum_le_sum fun l' _ => (by simp only [FE,Matrix.of_apply]; split_ifs <;> simp : (abs (FE l l')) ≤ (abs (firstDif ν g ε v cE cE1 fE l l')))).trans (hrE l))
    (fun l' => (sum_le_sum fun l _ => (by simp only [FE,Matrix.of_apply]; split_ifs <;> simp : (abs (FE l l')) ≤ (abs (firstDif ν g ε v cE cE1 fE l l')))).trans (hcE' l'))
    x z
  have b2 := band_form FO (R+1) suppO
    (fun l => (sum_le_sum fun l' _ => (by simp only [FO,Matrix.of_apply]; split_ifs <;> simp : (abs (FO l l')) ≤ (abs (firstDif ν g ε v cO cO1 fO l l')))).trans (hrO l))
    (fun l' => (sum_le_sum fun l _ => (by simp only [FO,Matrix.of_apply]; split_ifs <;> simp : (abs (FO l l')) ≤ (abs (firstDif ν g ε v cO cO1 fO l l')))).trans (hcO' l'))
    z z
  have hk : 0 ≤ g*B/(2*n)*F1 := by
    have : 0 ≤ B := (abs_nonneg _).trans (hBE 0 ⟨le_rfl,zero_le_one⟩)
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hFE (Classical.arbitrary I)); positivity
  have hC : 0 ≤ Cr := (sum_nonneg fun u _ => abs_nonneg _).trans (hrE (Classical.arbitrary I))
  have w1 : wsum (fun _ => 1) w=∑ l,x l^2+∑ l,z l^2 := by simp [wsum,x,z]
  have w2 : wsum (bandW (R+1)) w=∑ l,bandW (R+1) l*x l^2+∑ l,bandW (R+1) l*z l^2 := by simp [wsum,x,z]
  rw [w1,w2]
  have s1 : 0 ≤ ∑ l,x l^2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ l,bandW (R+1) l*x l^2 := sum_nonneg fun l _ => mul_nonneg (bandW_nonneg _ _) (sq_nonneg _)
  have s3 : 0 ≤ ∑ l,z l^2 := sum_nonneg fun _ _ => sq_nonneg _
  have s4 : 0 ≤ ∑ l,bandW (R+1) l*z l^2 := sum_nonneg fun l _ => mul_nonneg (bandW_nonneg _ _) (sq_nonneg _)
  refine (abs_add_le _ _).trans ?_
  have a1 := abs_sub (bil IE x z) (bil IO z z)
  have a2 := abs_sub (bil FE x z) (bil FO z z)
  nlinarith [mul_nonneg hk s1,mul_nonneg hk s3,mul_nonneg hC s2,mul_nonneg hC s4]

section
open scoped Matrix.Norms.L2Operator

theorem bil_en {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (a b : X → ℝ) :
    |bil A a b| ≤ ‖A‖*(FiniteMin.en a*FiniteMin.en b) := by
  rw [bil_dot]
  have cs := abs_real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ X) (WithLp.toLp 2 (A *ᵥ b))
  have hi : inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ X) (WithLp.toLp 2 (A *ᵥ b))=a ⬝ᵥ (A *ᵥ b) := by
    simp only [PiLp.inner_apply,dotProduct]
    exact sum_congr rfl fun x _ => by rw [real_inner_eq_re_inner]; simp [mul_comm]
  rw [hi] at cs
  have hx : FiniteMin.en (A *ᵥ b) ≤ ‖A‖*FiniteMin.en b := by
    have := A.l2_opNorm_mulVec (WithLp.toLp 2 b)
    simpa [FiniteMin.en] using this
  have na : 0 ≤ FiniteMin.en a := norm_nonneg _
  calc _ ≤ FiniteMin.en a*FiniteMin.en (A *ᵥ b) := cs
    _ ≤ FiniteMin.en a*(‖A‖*FiniteMin.en b) := mul_le_mul_of_nonneg_left hx na
    _=_ := by ring

theorem bil_pert_eq {X : Type*} [Fintype X] (H P : Matrix X X ℝ) (y : X → ℝ) :
    bil (Pᵀ*H+H*P) y y=bil H (P *ᵥ y) y+bil H y (P *ᵥ y) := by
  rw [bil_add]
  unfold bil
  rw [pair_left,pair_right]
  simp only [transpose_apply,mulVec,dotProduct]

/-- **A perturbation of the generator, operator-norm form**: `|⟨y,(P^TH+HP)y⟩|≤2‖H‖‖Py‖‖y‖`. -/
theorem pert_en {X : Type*} [Fintype X] [DecidableEq X] (H P : Matrix X X ℝ) (y : X → ℝ) :
    |bil (Pᵀ*H+H*P) y y| ≤ 2*‖H‖*(FiniteMin.en (P *ᵥ y)*FiniteMin.en y) := by
  rw [bil_pert_eq]
  have h1 := bil_en H (P *ᵥ y) y
  have h2 := bil_en H y (P *ᵥ y)
  refine (abs_add_le _ _).trans ?_
  nlinarith


end

/-- The polarization off-diagonal half. -/
def ohalf (X : Matrix J J ℝ) : Matrix J J ℝ := (1/2:ℝ) • (X+rotS*X*rotS)

theorem dhalf_ohalf (X : Matrix J J ℝ) : dhalf (n:=n) (M:=M) X+ohalf X=X := by
  simp only [dhalf,ohalf]; module

/-- The physical first-order block matrix. -/
def physM (P Q : Matrix I I ℝ) : Matrix J J ℝ :=
  fromBlocks 0 ((1/2:ℝ) • P) ((1/2:ℝ) • Pᵀ) (-((1/2:ℝ) • (Q+Qᵀ)))

/-- **The one-leg decomposition of the transport derivative** (le:dir-transport). For the
realization `A_a` at the open root `U`, a homological correction `H`, and any readout matrix `RD`,
`n·2⟨B_1y,A_ay⟩+⟨y,D_BHy⟩` is the readout plus the potential tail minus the friction, plus five
remainders: the first-order expansion (`expand_form`), the change of root (`root_swap_bound`), the
diagonal readout (`read_leg`), the off-diagonal removal (`transport_offdiag`) and the change of
generator in `D_BH` (`pert_en`). -/
theorem transport_decomp {ν : ℝ} {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hE : Eᵀ=E) (hO : Oᵀ=-O)
    (hp : (bareRoot ν n M)ᵀ=bareRoot ν n M) (mE mO TE TO : Matrix I I ℝ) (H RD : Matrix J J ℝ) (y : J → ℝ) :
    let B := (energyDriftMatrix U)ᵀ
    let PE := (n:ℝ) • (U*U*E-E*(U*U))
    let PO := (n:ℝ) • (U*U*O-O*(U*U))
    let A := Dm ν*physM mE mO*Dm (n:=n) (M:=M) ν
    let P := rootPert (U-bareRoot ν n M)-faceGamma
    (n:ℝ)*(2*((B *ᵥ y) ⬝ᵥ (realMat U E O *ᵥ y)))+bil (Bᵀ*H+H*B) y y=
      bil RD y y+bil (physM TE TO) (dmv U y) (dmv U y)-
        (n:ℝ)*(2*((fun i => y (Sum.inr i)) ⬝ᵥ (((1/2:ℝ) • (U*U*E+E*(U*U))) *ᵥ
          (diagonal friction *ᵥ fun i => y (Sum.inr i))))+
          2*((U *ᵥ fun i => y (Sum.inl i)) ⬝ᵥ (O *ᵥ (diagonal friction *ᵥ fun i => y (Sum.inr i)))))+
        (bil (physM PE PO) (dmv U y) (dmv U y)-bil (physM mE mO) (dmv U y) (dmv U y)-
          bil (physM TE TO) (dmv U y) (dmv U y))+
        bil (U-bareRoot ν n M) (y ∘ Sum.inl) (fun x => ∑ u,mE x u*y (Sum.inr u))+
        (bil (dhalf A) y y-bil RD y y)+
        bil ((perGen ν n M)ᵀ*H+H*perGen ν n M+ohalf A) y y+
        bil (Pᵀ*H+H*P) y y := by
  intro B PE PO A P
  have d1 := deriv_bil (n:=n) (M:=M) hU hE hO y
  have d2 := root_swap_eq U (bareRoot ν n M) mE mO hU hp y
  have hD : (Dm (n:=n) (M:=M) ν)ᵀ=Dm ν := by
    simp only [Dm,fromBlocks_transpose,hp,transpose_zero,transpose_one]
  have d3 : bil A y y=bil (physM mE mO) (dmv (bareRoot ν n M) y) (dmv (bareRoot ν n M) y) := by
    simp only [A]; rw [bil_dm _ _ hD]; rfl
  have d4 : bil A y y=bil (dhalf A) y y+bil (ohalf A) y y := by rw [← bil_add,dhalf_ohalf]
  have hB : B=perGen ν n M+P := by
    simp only [B,P,perGen]; rw [driftT_split hU hp]; abel
  have d5 : bil (Bᵀ*H+H*B) y y=bil ((perGen ν n M)ᵀ*H+H*perGen ν n M) y y+bil (Pᵀ*H+H*P) y y := by
    rw [← bil_add,hB,transpose_add]; congr 1; noncomm_ring
  have d6 : bil ((perGen ν n M)ᵀ*H+H*perGen ν n M+ohalf A) y y=
      bil ((perGen ν n M)ᵀ*H+H*perGen ν n M) y y+bil (ohalf A) y y := bil_add _ _ _ _
  simp only [physM] at d2 d3 ⊢
  rw [d1,d5,d6]
  simp only [B] at d1
  linarith [d2,d3,d4]

/-- The band norm of the energy coordinates is the layer sum of `dir_band_slab`. -/
theorem band_wsum (U : Matrix I I ℝ) (y : J → ℝ) (D : ℕ) :
    wsum (bandW D) (dmv U y)=∑ a ∈ (univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ D),
      (‖layerV (U *ᵥ fun i => y (Sum.inl i)) a‖^2+‖layerV (fun i => y (Sum.inr i)) a‖^2) := by
  simp only [wsum,dmv_inl,dmv_inr,layerV,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [sum_filter,← sum_add_distrib]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : endDepth a ≤ D
  · rw [if_pos h,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hx : depthR (n:=n) (M:=M) (a,x) ≤ (D:ℝ) := by
      simp only [depthR]; exact_mod_cast h
    simp only [bandW,if_pos hx,one_mul,mulVec,dotProduct]
  · rw [if_neg h]
    have hx : ∀ x,¬ depthR (n:=n) (M:=M) (a,x) ≤ (D:ℝ) := by
      intro x hx; apply h; simp only [depthR] at hx; exact_mod_cast hx
    simp [bandW,hx]

/-- **The face band is paid by the face momenta** (le:dir-boundary, first inequality, at the
Hartree root): `\|E_D(Um,p)\|^2≤C_D\sum_{l\le2D+1}\|\Gamma B_1^ly\|^2`. -/
theorem band_pay {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (y : J → ℝ) (D : ℕ) :
    wsum (bandW D) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y) ≤
      (2*(D+1))*(16*(2*ν^2+14)^(2*D)*(2*D+2))*
        ∑ l ∈ range (2*D+2),faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2 := by
  rw [band_wsum]; exact dir_band_slab hν hε hs y D

/-- **A form with a two-sided weight on the entries**: if `|X(l,l')|≤(w_l+w_{l'})|E(l,l')|`,
`w≥0`, the weights on the support of `E` are comparable within a factor `q`, and the row and
column sums of `|E|` are at most `F`, then `|⟨x,Xz⟩|≤\frac{1+q}2F(\sum wx^2+\sum wz^2)`. -/
theorem wpair_form (X E : Matrix I I ℝ) (w : I → ℝ) (hw : ∀ l,0 ≤ w l) {q F : ℝ} (hq0 : 0 ≤ q)
    (hX : ∀ l l',(abs (X l l')) ≤ (w l+w l')*(abs (E l l')))
    (hq : ∀ l l',E l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hr : ∀ l,∑ l',(abs (E l l')) ≤ F) (hc : ∀ l',∑ l,(abs (E l l')) ≤ F) (x z : I → ℝ) :
    |bil X x z| ≤ (1+q)/2*F*(∑ l,w l*x l^2+∑ l,w l*z l^2) := by
  have pt : ∀ l l',(abs (X l l'))*(abs (x l))*(abs (z l')) ≤
      (1+q)/2*(abs (E l l'))*(w l*x l^2+w l'*z l'^2) := by
    intro l l'
    by_cases hE : E l l'=0
    · have : (abs (X l l'))=0 := le_antisymm (by simpa [hE] using hX l l') (abs_nonneg _)
      rw [this,hE]; simp
    obtain ⟨h1,h2⟩ := hq l l' hE
    have ha := abs_nonneg (E l l')
    have hx := abs_nonneg (x l); have hz := abs_nonneg (z l')
    have hxx : x l^2=(abs (x l))^2 := (sq_abs _).symm
    have hzz : z l'^2=(abs (z l'))^2 := (sq_abs _).symm
    rw [hxx,hzz]
    have amgm1 : w l*((abs (x l))*(abs (z l'))) ≤ w l*(abs (x l))^2/2+q*w l'*(abs (z l'))^2/2 := by
      nlinarith [mul_nonneg (hw l) (sq_nonneg ((abs (x l))-(abs (z l')))),mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (abs (z l'))),hw l']
    have amgm2 : w l'*((abs (x l))*(abs (z l'))) ≤ q*w l*(abs (x l))^2/2+w l'*(abs (z l'))^2/2 := by
      nlinarith [mul_nonneg (hw l') (sq_nonneg ((abs (x l))-(abs (z l')))),mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (abs (x l))),hw l]
    have hxz := mul_nonneg hx hz
    calc (abs (X l l'))*(abs (x l))*(abs (z l')) ≤ (w l+w l')*(abs (E l l'))*((abs (x l))*(abs (z l'))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hX l l') hxz
      _=(abs (E l l'))*(w l*((abs (x l))*(abs (z l')))+w l'*((abs (x l))*(abs (z l')))) := by ring
      _ ≤ (abs (E l l'))*((w l*(abs (x l))^2/2+q*w l'*(abs (z l'))^2/2)+(q*w l*(abs (x l))^2/2+w l'*(abs (z l'))^2/2)) :=
          mul_le_mul_of_nonneg_left (add_le_add amgm1 amgm2) ha
      _=_ := by ring
  have tot : |bil X x z| ≤ (1+q)/2*F*(∑ l,w l*x l^2+∑ l,w l*z l^2) := by
    unfold bil
    calc |∑ l,∑ l',x l*X l l'*z l'| ≤ ∑ l,∑ l',(abs (X l l'))*(abs (x l))*(abs (z l')) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun l' _ => le_of_eq (by rw [abs_mul,abs_mul]; ring)))
      _ ≤ ∑ l,∑ l',(1+q)/2*(abs (E l l'))*(w l*x l^2+w l'*z l'^2) :=
          sum_le_sum fun l _ => sum_le_sum fun l' _ => pt l l'
      _=(1+q)/2*(∑ l,(∑ l',(abs (E l l')))*(w l*x l^2)+∑ l',(∑ l,(abs (E l l')))*(w l'*z l'^2)) := by
          simp only [mul_add,sum_add_distrib,mul_sum,sum_mul]
          rw [sum_comm (f := fun l l' => (1+q)/2*(abs (E l l'))*(w l'*z l'^2))]
          congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ (1+q)/2*(∑ l,F*(w l*x l^2)+∑ l',F*(w l'*z l'^2)) := by
          have : 0 ≤ (1+q)/2 := by linarith
          gcongr with l _ l' _
          · have := hw l; positivity
          · exact hr l
          · have := hw l'; positivity
          · exact hc l'
      _=_ := by rw [← mul_sum,← mul_sum]; ring
  exact tot

/-- **The potential tail is paid by a depth weight** (le:dir-transport, "the tail `v_l` of the
self-consistent potential costs `C n ε‖(D_κ)Z‖^2`"): if `|3ε(v_l-\bar c)|≤C_vw_l`, then
`|⟨x,\mathrm{tailM}\,z⟩|≤nC_v\frac{1+q}2F(\sum wx^2+\sum wz^2)`. -/
theorem tail_form (ε : ℝ) (v : Field n M) (cb : ℝ) (w : I → ℝ) (hw : ∀ l,0 ≤ w l) {Cv q F : ℝ}
    (hCv : 0 ≤ Cv) (hq0 : 0 ≤ q) (hv : ∀ l,|3*ε*(v l-cb)| ≤ Cv*w l) (E : Matrix I I ℝ)
    (hq : ∀ l l',E l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hr : ∀ l,∑ l',(abs (E l l')) ≤ F) (hc : ∀ l',∑ l,(abs (E l l')) ≤ F) (x z : I → ℝ) :
    |bil (tailM ε v E) x z| ≤ (1+q)/2*((n:ℝ)*Cv*F)*(∑ l,w l*x l^2+∑ l,w l*z l^2) := by
  have hnC : 0 ≤ (n:ℝ)*Cv := by positivity
  refine wpair_form _ (((n:ℝ)*Cv) • E) w hw hq0 (fun l l' => ?_) (fun l l' h => hq l l' (fun h0 => h (by simp [h0])))
    (fun l => ?_) (fun l' => ?_) x z
  · simp only [tailM,smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast,abs_of_nonneg hnC]
    have e : 3*ε*(v l-v l')=3*ε*(v l-cb)-3*ε*(v l'-cb) := by ring
    have h1 : |3*ε*(v l-v l')| ≤ Cv*w l+Cv*w l' := by
      rw [e]; exact (abs_sub _ _).trans (add_le_add (hv l) (hv l'))
    have h3 : (abs (3:ℝ))*(abs ε)*(abs (v l-v l'))=(abs (3*ε*(v l-v l'))) := by rw [abs_mul,abs_mul]
    rw [h3]
    have := abs_nonneg (E l l')
    calc (n:ℝ)*((abs (3*ε*(v l-v l')))*(abs (E l l'))) ≤ (n:ℝ)*((Cv*w l+Cv*w l')*(abs (E l l'))) := by gcongr
      _=_ := by ring
  · simp only [smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hnC,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr l) hnC
  · simp only [smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hnC,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc l') hnC

/-- The tail of the physical block matrix. -/
theorem tail_phys (ε : ℝ) (v : Field n M) (cb : ℝ) (w : I → ℝ) (hw : ∀ l,0 ≤ w l) {Cv q F : ℝ}
    (hCv : 0 ≤ Cv) (hq0 : 0 ≤ q) (hv : ∀ l,|3*ε*(v l-cb)| ≤ Cv*w l) (E O : Matrix I I ℝ)
    (hqE : ∀ l l',E l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hrE : ∀ l,∑ l',(abs (E l l')) ≤ F) (hcE : ∀ l',∑ l,(abs (E l l')) ≤ F)
    (hqO : ∀ l l',O l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hrO : ∀ l,∑ l',(abs (O l l')) ≤ F) (hcO : ∀ l',∑ l,(abs (O l l')) ≤ F) (y : J → ℝ) :
    |bil (physM (tailM ε v E) (tailM ε v O)) y y| ≤ 3*((1+q)/2*((n:ℝ)*Cv*F))*wsum w y := by
  rw [physM,phys_form]
  have h1 := tail_form ε v cb w hw hCv hq0 hv E hqE hrE hcE (y ∘ Sum.inl) (y ∘ Sum.inr)
  have h2 := tail_form ε v cb w hw hCv hq0 hv O hqO hrO hcO (y ∘ Sum.inr) (y ∘ Sum.inr)
  have hk : 0 ≤ (1+q)/2*((n:ℝ)*Cv*F) := by
    have : 0 ≤ F := (sum_nonneg fun _ _ => abs_nonneg _).trans (hrE (Classical.arbitrary I))
    have : 0 ≤ (1+q)/2 := by linarith
    positivity
  have s1 : 0 ≤ ∑ l,w l*(y ∘ Sum.inl) l^2 := sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  have s2 : 0 ≤ ∑ l,w l*(y ∘ Sum.inr) l^2 := sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  have hws : wsum w y=∑ l,w l*(y ∘ Sum.inl) l^2+∑ l,w l*(y ∘ Sum.inr) l^2 := rfl
  rw [hws]
  refine (abs_sub _ _).trans ?_
  nlinarith [mul_nonneg hk s1,mul_nonneg hk s2]

/-- On the range of a midpoint kernel the face weights `e^{-α·depth}` are comparable within
`e^{αR}`. -/
theorem midK_weight {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (c : ℝ → ℝ) {α : ℝ} (ha : 0 ≤ α)
    (l l' : I) (h : midK n c f l l' ≠ 0) :
    endWeight α l ≤ Real.exp (α*R)*endWeight α l' ∧ endWeight α l' ≤ Real.exp (α*R)*endWeight α l := by
  have hn : ¬ (R+1 ≤ l.1.val-l'.1.val ∨ R+1 ≤ l'.1.val-l.1.val) := fun hc => h (midK_range hf c l l' hc)
  push Not at hn
  obtain ⟨h1,h2⟩ := hn
  have hl := l.1.isLt; have hl' := l'.1.isLt
  have hd1 : (endDepth l.1:ℝ) ≤ endDepth l'.1+R := by
    unfold endDepth; exact_mod_cast (by omega : min l.1.val (n-l.1.val) ≤ min l'.1.val (n-l'.1.val)+R)
  have hd2 : (endDepth l'.1:ℝ) ≤ endDepth l.1+R := by
    unfold endDepth; exact_mod_cast (by omega : min l'.1.val (n-l'.1.val) ≤ min l.1.val (n-l.1.val)+R)
  unfold endWeight
  constructor
  · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith

/-- Normal range `R`: entries vanish beyond `R` layers. -/
def NFar (R : ℕ) (X : Matrix I I ℝ) : Prop :=
  ∀ l l' : I,(R+1 ≤ l.1.val-l'.1.val ∨ R+1 ≤ l'.1.val-l.1.val) → X l l'=0

theorem nfar_midK {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (c : ℝ → ℝ) : NFar R (midK n c f) :=
  fun l l' h => midK_range hf c l l' h

theorem nfar_hartree (ν g ε : ℝ) (v : Field n M) : NFar 1 (hartreeMatrix ν g ε v) := by
  intro l l' h
  apply hartree_range
  omega

theorem nfar_mul {R1 R2 : ℕ} {A B : Matrix I I ℝ} (hA : NFar R1 A) (hB : NFar R2 B) : NFar (R1+R2) (A*B) := by
  intro l l' h
  rw [mul_apply]
  refine sum_eq_zero fun u _ => ?_
  by_cases hu : R1+1 ≤ l.1.val-u.1.val ∨ R1+1 ≤ u.1.val-l.1.val
  · rw [hA l u hu,zero_mul]
  · rw [hB u l' (by omega),mul_zero]

theorem nfar_add {R : ℕ} {A B : Matrix I I ℝ} (hA : NFar R A) (hB : NFar R B) : NFar R (A+B) := by
  intro l l' h; rw [add_apply,hA l l' h,hB l l' h,add_zero]

theorem nfar_smul {R : ℕ} {A : Matrix I I ℝ} (hA : NFar R A) (c : ℝ) : NFar R (c • A) := by
  intro l l' h; rw [smul_apply,hA l l' h,smul_zero]

theorem nfar_mono {R R' : ℕ} (hR : R ≤ R') {A : Matrix I I ℝ} (hA : NFar R A) : NFar R' A :=
  fun l l' h => hA l l' (by omega)

/-- **A finite-range matrix against the friction is a face-band form** (le:dir-transport, "terms
confined to a fixed face band, coming from … the friction"):
`|⟨a,X\Gamma b⟩|≤2A(\frac12\|E_Ra\|^2+\frac12\|E_Rb\|^2)`. -/
theorem friction_bil {R : ℕ} {X : Matrix I I ℝ} (hX : NFar R X) {A : ℝ}
    (hr : ∀ l,∑ l',(abs (X l l')) ≤ A) (hc : ∀ l',∑ l,(abs (X l l')) ≤ A) (a b : I → ℝ) :
    |bil X a (diagonal friction *ᵥ b)| ≤ 2*A*((1/2)*∑ l,bandW R l*a l^2+(1/2)*∑ l,bandW R l*b l^2) := by
  have e : bil X a (diagonal friction *ᵥ b)=bil (X*diagonal (friction (n:=n) (M:=M))) a b := by
    rw [bil_dot,bil_dot,← mulVec_mulVec]
  rw [e]
  have hY : ∀ l l',(X*diagonal (friction (n:=n) (M:=M))) l l'=X l l'*friction l' := fun l l' => by rw [mul_diagonal]
  refine band_form _ R (fun l l' h => ?_) (fun l => ?_) (fun l' => ?_) a b
  · rw [hY] at h
    have h1 : X l l' ≠ 0 := left_ne_zero_of_mul h
    have h2 : friction l' ≠ 0 := right_ne_zero_of_mul h
    have hf : l'.1=0 ∨ l'.1=Fin.last n := by
      by_contra hc; push Not at hc; apply h2; simp [friction,hc.1,hc.2]
    have hn : ¬ (R+1 ≤ l.1.val-l'.1.val ∨ R+1 ≤ l'.1.val-l.1.val) := fun hc => h1 (hX l l' hc)
    have hl := l.1.isLt
    simp only [depthR]
    rcases hf with hf | hf
    · have : l'.1.val=0 := by rw [hf]; rfl
      constructor <;> norm_cast <;> omega
    · have : l'.1.val=n := by rw [hf]; rfl
      constructor <;> norm_cast <;> omega
  · calc ∑ l',(abs ((X*diagonal (friction (n:=n) (M:=M))) l l')) ≤ ∑ l',2*(abs (X l l')) := sum_le_sum fun l' _ => by
          rw [hY,abs_mul]; have := friction_abs_le l'; have := abs_nonneg (X l l'); nlinarith
      _ ≤ 2*A := by rw [← mul_sum]; linarith [hr l]
  · calc ∑ l,(abs ((X*diagonal (friction (n:=n) (M:=M))) l l')) ≤ ∑ l,2*(abs (X l l')) := sum_le_sum fun l _ => by
          rw [hY,abs_mul]; have := friction_abs_le l'; have := abs_nonneg (X l l'); nlinarith
      _ ≤ 2*A := by rw [← mul_sum]; linarith [hc l']

/-- **The friction terms of the transport derivative are face-band forms.** -/
theorem friction_terms {R : ℕ} {U P O : Matrix I I ℝ} (hP : NFar R P) (hO : NFar R O) {A : ℝ}
    (hrP : ∀ l,∑ l',(abs (P l l')) ≤ A) (hcP : ∀ l',∑ l,(abs (P l l')) ≤ A)
    (hrO : ∀ l,∑ l',(abs (O l l')) ≤ A) (hcO : ∀ l',∑ l,(abs (O l l')) ≤ A) (y : J → ℝ) :
    |(n:ℝ)*(2*((fun i => y (Sum.inr i)) ⬝ᵥ (P *ᵥ (diagonal friction *ᵥ fun i => y (Sum.inr i))))+
        2*((U *ᵥ fun i => y (Sum.inl i)) ⬝ᵥ (O *ᵥ (diagonal friction *ᵥ fun i => y (Sum.inr i)))))| ≤
      (n:ℝ)*(6*A)*wsum (bandW R) (dmv U y) := by
  have h1 := friction_bil hP hrP hcP (fun i => y (Sum.inr i)) (fun i => y (Sum.inr i))
  have h2 := friction_bil hO hrO hcO (U *ᵥ fun i => y (Sum.inl i)) (fun i => y (Sum.inr i))
  rw [bil_dot] at h1 h2
  have hw : wsum (bandW R) (dmv U y)=∑ l,bandW R l*(U *ᵥ fun i => y (Sum.inl i)) l^2+
      ∑ l,bandW R l*y (Sum.inr l)^2 := by
    simp only [wsum,dmv_inl,dmv_inr]; rfl
  rw [hw]
  have hA : 0 ≤ A := (sum_nonneg fun _ _ => abs_nonneg _).trans (hrP (Classical.arbitrary I))
  have s1 : 0 ≤ ∑ l,bandW R l*(U *ᵥ fun i => y (Sum.inl i)) l^2 :=
    sum_nonneg fun l _ => mul_nonneg (bandW_nonneg _ _) (sq_nonneg _)
  have s2 : 0 ≤ ∑ l,bandW R l*y (Sum.inr l)^2 := sum_nonneg fun l _ => mul_nonneg (bandW_nonneg _ _) (sq_nonneg _)
  rw [abs_mul,Nat.abs_cast,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_two]
  nlinarith [mul_nonneg hA s1,mul_nonneg hA s2]

theorem sq_row {X : Type*} [Fintype X] (a b : X → ℝ) (ha : ∀ u,0 ≤ a u) :
    (∑ u,a u*b u)^2 ≤ (∑ u,a u)*∑ u,a u*b u^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun u => Real.sqrt (a u)) (fun u => Real.sqrt (a u)*b u)
  have e1 : ∀ u,Real.sqrt (a u)*(Real.sqrt (a u)*b u)=a u*b u := fun u => by
    rw [← mul_assoc,Real.mul_self_sqrt (ha u)]
  have e2 : ∀ u,Real.sqrt (a u)^2=a u := fun u => Real.sq_sqrt (ha u)
  have e3 : ∀ u,(Real.sqrt (a u)*b u)^2=a u*b u^2 := fun u => by rw [mul_pow,e2]
  simpa only [e1,e2,e3] using h

/-- A face-localized kernel maps into the face-weighted norm:
`\sum_l(Xv)_l^2≤(LC_s)^2\sum_ue^{-s\,\mathrm{depth}\,u}v_u^2`. -/
theorem sumsq_face (X : Matrix I I ℝ) {L s : ℝ} (hs : 0<s) (hL : 0 ≤ L)
    (hX : ∀ x y,|X x y| ≤ L*Real.exp (-s*faceDist x y)) (v : I → ℝ) :
    ∑ l,(X *ᵥ v) l^2 ≤ (L*faceC s)^2*∑ u,Real.exp (-s*faceDepth u)*v u^2 := by
  have hC : 0 ≤ L*faceC s := by unfold faceC; have := hs.le; positivity
  have row : ∀ l,∑ u,(abs (X l u)) ≤ L*faceC s := fun l => by
    calc _ ≤ ∑ u,L*Real.exp (-s*faceDist l u) := sum_le_sum fun u _ => hX l u
      _=L*∑ u,Real.exp (-s*faceDist l u) := by rw [mul_sum]
      _ ≤ L*(Real.exp (-s*faceDepth l)*faceC s) := mul_le_mul_of_nonneg_left (face_row hs l) hL
      _ ≤ L*(1*faceC s) := by
          have : Real.exp (-s*faceDepth l) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
            nlinarith)
          have : 0 ≤ faceC s := by unfold faceC; have := hs.le; positivity
          gcongr
      _=_ := by ring
  have col : ∀ u,∑ l,(abs (X l u)) ≤ L*faceC s*Real.exp (-s*faceDepth u) := fun u => by
    calc _ ≤ ∑ l,L*Real.exp (-s*faceDist l u) := sum_le_sum fun l _ => hX l u
      _=L*∑ l,Real.exp (-s*faceDist l u) := by rw [mul_sum]
      _ ≤ L*(Real.exp (-s*faceDepth u)*faceC s) := mul_le_mul_of_nonneg_left (face_col hs u) hL
      _=_ := by ring
  have pt : ∀ l,(X *ᵥ v) l^2 ≤ (L*faceC s)*∑ u,(abs (X l u))*v u^2 := by
    intro l
    have h1 : |(X *ᵥ v) l| ≤ ∑ u,(abs (X l u))*(abs (v u)) := by
      simp only [mulVec,dotProduct]
      exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    have h2 := sq_row (fun u => (abs (X l u))) (fun u => (abs (v u))) (fun u => abs_nonneg _)
    simp only [sq_abs] at h2
    have h0 : 0 ≤ ∑ u,(abs (X l u))*(abs (v u)) := sum_nonneg fun u _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h3 : 0 ≤ ∑ u,(abs (X l u))*v u^2 := sum_nonneg fun u _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (X *ᵥ v) l^2=|(X *ᵥ v) l|^2 := (sq_abs _).symm
      _ ≤ (∑ u,(abs (X l u))*(abs (v u)))^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (row l) h3
  calc ∑ l,(X *ᵥ v) l^2 ≤ ∑ l,(L*faceC s)*∑ u,(abs (X l u))*v u^2 := sum_le_sum fun l _ => pt l
    _=(L*faceC s)*∑ u,(∑ l,(abs (X l u)))*v u^2 := by
        rw [← mul_sum,sum_comm]; congr 1; exact sum_congr rfl fun u _ => by rw [sum_mul]
    _ ≤ (L*faceC s)*∑ u,(L*faceC s*Real.exp (-s*faceDepth u))*v u^2 := by
        gcongr with u _; exact col u
    _=_ := by rw [mul_sum,mul_sum]; exact sum_congr rfl fun u _ => by ring

section
open scoped Matrix.Norms.L2Operator

theorem sumsq_opn {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (v : X → ℝ) :
    ∑ l,(A *ᵥ v) l^2 ≤ ‖A‖^2*∑ l,v l^2 := by
  have hx : FiniteMin.en (A *ᵥ v) ≤ ‖A‖*FiniteMin.en v := by
    have := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
    simpa [FiniteMin.en] using this
  have h0 : 0 ≤ FiniteMin.en (A *ᵥ v) := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 hx 2
  rw [mul_pow,FiniteMin.en_sq,FiniteMin.en_sq] at h2
  simpa [dotProduct,sq] using h2

/-- **The change of generator in the derivative of the correction** (le:dir-transport, the
correction `H` along `B_1=J+D(U-U')-\Gamma` instead of `J`): for any precision `δ>0`,
`|⟨y,(P^TH+HP)y⟩|≤‖H‖(δ\|y\|^2+δ^{-1}(4e^2\|y\|^2+(4(LC_s)^2+8)\|y\|^2_{e^{-s\,\mathrm{depth}}}))`. -/
theorem pert_face (H : Matrix J J ℝ) (U U1 U' : Matrix I I ℝ) {e L s δ : ℝ} (hs : 0<s) (hL : 0 ≤ L)
    (he : ‖U-U1‖ ≤ e) (hX : ∀ x y,|(U1-U') x y| ≤ L*Real.exp (-s*faceDist x y)) (hδ : 0<δ) (y : J → ℝ) :
    let P := rootPert (U-U')-faceGamma (n:=n) (M:=M)
    |bil (Pᵀ*H+H*P) y y| ≤ ‖H‖*(δ*wsum (fun _ => 1) y+δ⁻¹*(4*e^2*wsum (fun _ => 1) y+
      (4*(L*faceC s)^2+8)*wsum (fun x => Real.exp (-s*faceDepth x)) y)) := by
  intro P
  rw [bil_pert_eq]
  set w : I → ℝ := fun x => Real.exp (-s*faceDepth x)
  have hw : ∀ x,0 ≤ w x := fun x => (Real.exp_pos _).le
  -- the vector `Py`
  set X := U-U'
  have hPl : ∀ l,(P *ᵥ y) (Sum.inl l)=-(X *ᵥ fun i => y (Sum.inr i)) l := by
    intro l; simp [P,rootPert,faceGamma,mulVec,dotProduct,Fintype.sum_sum_type,sub_apply,fromBlocks]
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by simp only [X,sub_apply]; ring
  have hPr : ∀ l,(P *ᵥ y) (Sum.inr l)=(X *ᵥ fun i => y (Sum.inl i)) l-friction l*y (Sum.inr l) := by
    intro l
    simp [P,rootPert,faceGamma,mulVec,dotProduct,Fintype.sum_sum_type,sub_apply,fromBlocks,diagonal_apply,
      Finset.sum_ite_eq]
    simp only [X,sub_apply]; ring
  -- `Σ(Xv)^2≤2e^2Σv^2+2(LC)^2Σwv^2`
  have hXv : ∀ v : I → ℝ,∑ l,(X *ᵥ v) l^2 ≤ 2*e^2*∑ l,v l^2+2*(L*faceC s)^2*∑ l,w l*v l^2 := by
    intro v
    have e0 : X=(U-U1)+(U1-U') := by simp only [X]; abel
    have h1 := sumsq_opn (U-U1) v
    have h2 := sumsq_face (U1-U') hs hL hX v
    have hn : ‖U-U1‖^2 ≤ e^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hv : 0 ≤ ∑ l,v l^2 := sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ l,(X *ᵥ v) l^2 ≤ ∑ l,(2*((U-U1) *ᵥ v) l^2+2*((U1-U') *ᵥ v) l^2) := sum_le_sum fun l _ => by
          rw [e0,add_mulVec,Pi.add_apply]; nlinarith [sq_nonneg (((U-U1) *ᵥ v) l-((U1-U') *ᵥ v) l)]
      _=2*∑ l,((U-U1) *ᵥ v) l^2+2*∑ l,((U1-U') *ᵥ v) l^2 := by rw [sum_add_distrib,mul_sum,mul_sum]
      _ ≤ 2*(e^2*∑ l,v l^2)+2*((L*faceC s)^2*∑ l,w l*v l^2) := by
          linarith [h1.trans (mul_le_mul_of_nonneg_right hn hv),h2]
      _=_ := by ring
  have hfr : ∀ l : I,friction l^2 ≤ 4*w l := by
    intro l
    by_cases h : friction l=0
    · rw [h]; have := hw l; nlinarith
    · have hf : l.1=0 ∨ l.1=Fin.last n := by
        by_contra hc; push Not at hc; apply h; simp [friction,hc.1,hc.2]
      have hd : faceDepth l=0 := by
        unfold faceDepth
        rcases hf with hf | hf
        · rw [hf]; simp
        · rw [hf]; simp
      have : w l=1 := by simp [w,hd]
      rw [this]
      have := friction_abs_le l
      have := sq_abs (friction l)
      nlinarith [abs_nonneg (friction l)]
  set ym : I → ℝ := fun i => y (Sum.inl i)
  set yp : I → ℝ := fun i => y (Sum.inr i)
  have hN : wsum (fun _ => 1) y=∑ l,ym l^2+∑ l,yp l^2 := by simp [wsum,ym,yp]
  have hW : wsum w y=∑ l,w l*ym l^2+∑ l,w l*yp l^2 := rfl
  have hPy : ∑ c,(P *ᵥ y) c^2 ≤ 4*e^2*wsum (fun _ => 1) y+(4*(L*faceC s)^2+8)*wsum w y := by
    rw [Fintype.sum_sum_type]
    simp only [hPl,hPr,neg_sq]
    have a1 := hXv yp
    have a2 := hXv ym
    have a3 : ∑ l,((X *ᵥ ym) l-friction l*yp l)^2 ≤ 2*∑ l,(X *ᵥ ym) l^2+8*∑ l,w l*yp l^2 := by
      calc _ ≤ ∑ l,(2*(X *ᵥ ym) l^2+8*(w l*yp l^2)) := sum_le_sum fun l _ => by
            have := hfr l
            nlinarith [sq_nonneg ((X *ᵥ ym) l+friction l*yp l),sq_nonneg (yp l),mul_le_mul_of_nonneg_right this (sq_nonneg (yp l))]
        _=_ := by rw [sum_add_distrib,mul_sum,mul_sum]
    rw [hN,hW]
    have s1 : 0 ≤ ∑ l,w l*ym l^2 := sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
    have s2 : 0 ≤ ∑ l,ym l^2 := sum_nonneg fun l _ => sq_nonneg _
    have s3 : 0 ≤ ∑ l,yp l^2 := sum_nonneg fun l _ => sq_nonneg _
    have s4 : 0 ≤ ∑ l,w l*yp l^2 := sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
    have : 0 ≤ (L*faceC s)^2 := sq_nonneg _
    have : 0 ≤ e^2 := sq_nonneg _
    nlinarith [mul_nonneg this s1,mul_nonneg this s4]
  have hy : ∑ c,y c^2=wsum (fun _ => 1) y := by rw [hN,Fintype.sum_sum_type]
  -- scaled operator-norm bound
  have ea : ∑ c,(P *ᵥ y) c^2=FiniteMin.en (P *ᵥ y)^2 := by rw [FiniteMin.en_sq]; simp [dotProduct,sq]
  have eb : ∑ c,y c^2=FiniteMin.en y^2 := by rw [FiniteMin.en_sq]; simp [dotProduct,sq]
  have amgm : FiniteMin.en (P *ᵥ y)*FiniteMin.en y ≤ (1/2)*δ⁻¹*FiniteMin.en (P *ᵥ y)^2+(1/2)*δ*FiniteMin.en y^2 := by
    have h0 := mul_nonneg hδ.le (sq_nonneg (δ⁻¹*FiniteMin.en (P *ᵥ y)-FiniteMin.en y))
    have e : δ*(δ⁻¹*FiniteMin.en (P *ᵥ y)-FiniteMin.en y)^2=
        δ⁻¹*FiniteMin.en (P *ᵥ y)^2-2*(FiniteMin.en (P *ᵥ y)*FiniteMin.en y)+δ*FiniteMin.en y^2 := by
      field_simp; ring
    rw [e] at h0
    linarith
  have hH := norm_nonneg H
  have b1 := bil_en H (P *ᵥ y) y
  have b2 := bil_en H y (P *ᵥ y)
  rw [mul_comm (FiniteMin.en y)] at b2
  have hsum : |bil H (P *ᵥ y) y+bil H y (P *ᵥ y)| ≤ ‖H‖*(δ⁻¹*∑ c,(P *ᵥ y) c^2+δ*∑ c,y c^2) := by
    rw [ea,eb]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left amgm hH]
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hH)
  rw [hy]
  have := mul_le_mul_of_nonneg_left hPy (inv_pos.mpr hδ).le
  linarith

end

theorem gm_L {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) : 0 ≤ L := by
  have := g.1 1 0; norm_num at this; linarith [abs_nonneg (c 1-c 0)]

theorem gm_c0 {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) : 0 ≤ c0 :=
  (abs_nonneg _).trans (g.2.1 0)

theorem gm_mono {L c0 F1 L' c0' F1' : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f)
    (hL : L ≤ L') (hc : c0 ≤ c0') (hF : F1 ≤ F1') : GoodMid (n:=n) L' c0' R F1' c f :=
  ⟨fun x y => (g.1 x y).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _)),fun x => (g.2.1 x).trans hc,g.2.2.1,
    fun v => (g.2.2.2.1 v).trans hF,fun v => (g.2.2.2.2 v).trans hF⟩

theorem gm_zero {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) :
    GoodMid (n:=n) L c0 R F1 (fun _ => 0) f :=
  ⟨fun x y => by simp only [sub_self,abs_zero]; exact mul_nonneg (gm_L g) (abs_nonneg _),
    fun x => by simp only [abs_zero]; exact gm_c0 g,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩

theorem gm_smul {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f)
    {a : ℝ} (ha : |a| ≤ 1) : GoodMid (n:=n) L c0 R F1 (fun x => a*c x) f := by
  refine ⟨fun x y => ?_,fun x => ?_,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩
  · show (abs (a*c x-a*c y)) ≤ _
    rw [← mul_sub,abs_mul]
    calc (abs a)*(abs (c x-c y)) ≤ 1*(abs (c x-c y)) := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact g.1 x y
  · show (abs (a*c x)) ≤ _
    rw [abs_mul]
    calc (abs a)*(abs (c x)) ≤ 1*(abs (c x)) := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact g.2.1 x

theorem gm_refl {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) :
    GoodMid (n:=n) L c0 R F1 c (reflP f) := by
  refine ⟨g.1,g.2.1,reflP_range g.2.2.1,fun v => ?_,fun v => ?_⟩
  · have := g.2.2.2.2 v
    simp only [reflP]
    refine le_of_eq_of_le (sum_congr rfl fun u _ => ?_) this
    congr 2 <;> [ring; abel]
  · have := g.2.2.2.1 v
    simp only [reflP]
    refine le_of_eq_of_le (sum_congr rfl fun u _ => ?_) this
    congr 2 <;> [ring; abel]

theorem gm_add {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f f' : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f)
    (g' : GoodMid (n:=n) L c0 R F1 c f') : GoodMid (n:=n) L c0 R (2*F1) c (fun d y => f d y+f' d y) := by
  refine ⟨g.1,g.2.1,fun d y h => by show f d y+f' d y=0; rw [g.2.2.1 d y h,g'.2.2.1 d y h,add_zero],fun v => ?_,fun v => ?_⟩
  · calc _ ≤ ∑ u : I,((abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2)))+(abs (f' ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2)))) :=
          sum_le_sum fun u _ => abs_add_le _ _
      _ ≤ F1+F1 := by rw [sum_add_distrib]; exact add_le_add (g.2.2.2.1 v) (g'.2.2.2.1 v)
      _=_ := by ring
  · calc _ ≤ ∑ u : I,((abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2)))+(abs (f' ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2)))) :=
          sum_le_sum fun u _ => abs_add_le _ _
      _ ≤ F1+F1 := by rw [sum_add_distrib]; exact add_le_add (g.2.2.2.2 v) (g'.2.2.2.2 v)
      _=_ := by ring

/-- The physical block matrix of midpoint kernels is a block matrix of midpoint kernels. -/
theorem phys_midK (c c' : ℝ → ℝ) (f f' : ℤ → Face M → ℝ) :
    physM (midK n c f) (midK n c' f')=fromBlocks (midK n (fun _ => 0) f) (midK n (fun x => (1/2)*c x) f)
      (midK n (fun x => (1/2)*c x) (reflP f)) (midK n (fun x => (-(1/2))*c' x) (fun d y => f' d y+reflP f' d y)) := by
  rw [physM,midK_transpose_gen,midK_transpose_gen]
  congr 1
  · ext l l'; simp [midK]
  · ext l l'; simp [midK]; ring
  · ext l l'; simp [midK,transpose_apply]; ring
  · ext l l'; simp only [midK,neg_apply,smul_apply,add_apply,transpose_apply,smul_eq_mul,reflP]; ring

/-- The bound of `transport_offdiag`. -/
def offBd (t s Qi Qu L c0 F1 : ℝ) (R : ℕ) (y : J → ℝ) : ℝ :=
  (1/2)*(2*(L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) y)+
        c0*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          (2*((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) y))))

/-- **The off-diagonal half of the one-leg first-order matrix is removed by the correction**
(le:dir-transport, "removed with precision (P2)"): `transport_offdiag` for the physical block matrix
of the two midpoint kernels `E_{gc'}(\mathrm{ndiff}\,f)`. -/
theorem offdiag_leg {ν : ℝ} (hν : 0<ν) {Qi Qu t s : ℝ} (hQi : 0 ≤ Qi) (hQu : 0 ≤ Qu) (ht : 0<t) (hts : t ≤ s)
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    (hu : ∀ i j : I,|bareRoot ν n M i j| ≤ Qu*Real.exp (-s*torusSteps i j))
    {L c0 F1 : ℝ} {R : ℕ} (hR : 2*R<n+1) {cE cO : ℝ → ℝ} {fE fO : ℤ → Face M → ℝ}
    (gE : GoodMid (n:=n) L c0 R F1 cE fE) (gO : GoodMid (n:=n) L c0 R F1 cO fO) (y : J → ℝ) :
    let A := Dm (n:=n) (M:=M) ν*physM (midK n cE fE) (midK n cO fO)*Dm ν
    let H : Matrix J J ℝ := (1/4:ℝ) • ((A*rotS-rotS*A)*Wm ν)
    |bil ((perGen ν n M)ᵀ*H+H*perGen ν n M+ohalf A) y y| ≤ offBd t s Qi Qu L c0 (2*F1) R y := by
  intro A H
  have hF : 0 ≤ F1 := (sum_nonneg fun _ _ => abs_nonneg _).trans (gE.2.2.2.1 (Classical.arbitrary I))
  have h2 : F1 ≤ 2*F1 := by linarith
  have h12 : |(1/2:ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h22 : |(-(1/2):ℝ)| ≤ 1 := by rw [abs_neg,abs_of_pos (by norm_num)]; norm_num
  have g11 := gm_mono (gm_zero gE) le_rfl le_rfl h2
  have g12 := gm_mono (gm_smul gE h12) le_rfl le_rfl h2
  have g21 := gm_mono (gm_smul (gm_refl gE) h12) le_rfl le_rfl h2
  have g22 := gm_add (gm_smul gO h22) (gm_smul (gm_refl gO) h22)
  have hA : A=Dm (n:=n) (M:=M) ν*fromBlocks (midK n (fun _ => 0) fE) (midK n (fun x => (1/2)*cE x) fE)
      (midK n (fun x => (1/2)*cE x) (reflP fE)) (midK n (fun x => (-(1/2))*cO x) (fun d y => fO d y+reflP fO d y))*
      Dm ν := by
    simp only [A]; rw [phys_midK]
  have := transport_offdiag hν hQi hQu ht hts hi hu (gm_L gE) (gm_c0 gE) hR g11 g12 g21 g22 y
  simp only [H,hA,ohalf,bil,offBd] at this ⊢
  exact this

end
end SlabHeat3D
