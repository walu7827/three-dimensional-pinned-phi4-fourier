import SlabHeat3D.M4DirAbsorb

/-!
# M4: the realization against the readout `[a]_i` at zeroth order

directional.tex, "Realization of a directional weight": "We write `[a]_i` for the symmetric product of
the position factors and the periodically sampled wave-number factors on leg `i`. On the tensors `Z_i`
the two differ by `η_*`, because the kernels can be moved past position multipliers and the slab
changed …". This is used for the term `∂_tS` of le:dir-transport, whose right side reads
`-[∂_ta]_i`.

`per_real_polMat`: the periodic realization `realMat Ω (perK a) (perK b)` is exactly the sampled
multiplier `polMat` of `Ω^2\hat a-isΩ\hat b`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped ComplexConjugate
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The periodic realization is the sampled multiplier**: `A_a=[a]` for translation-invariant
kernels and the bare periodic root. -/
theorem per_real_polMat {ν : ℝ} (hν : 0<ν) (a b : I → ℝ) :
    realMat (bareRoot ν n M) (perK a) (perK b)=polMat (fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1) := by
  set W := bareRoot ν n M
  set P := perK a
  set Q := perK b
  have hW : W=perK (fun d => W d 0) := root_perK hν
  have cP : W*P=P*W := by rw [hW]; exact perK_comm _ _
  have cQ : W*Q=Q*W := by rw [hW]; exact perK_comm _ _
  -- the realization equals its polarization-diagonal half
  have hX : realMat W P Q=(1/2:ℝ) • (realMat W P Q-rotS*realMat W P Q*rotS) := by
    have hG : (1/2:ℝ) • (realMat W P Q-rotS*realMat W P Q*rotS)=
        fromBlocks ((1/2:ℝ) • (W*P*W+(1/2:ℝ) • (W*W*P+P*(W*W)))) ((1/2:ℝ) • (W*Q-(-(Q*W))))
          ((1/2:ℝ) • (-(Q*W)-W*Q)) ((1/2:ℝ) • (W*P*W+(1/2:ℝ) • (W*W*P+P*(W*W)))) := by
      rw [realMat,rotS,fromBlocks_multiply,fromBlocks_multiply]
      ext (i|i) (j|j) <;> simp <;> ring
    rw [hG,realMat]
    have e1 : W*P*W=W*W*P := by rw [Matrix.mul_assoc,← cP,← Matrix.mul_assoc]
    have e2 : P*(W*W)=W*W*P := by rw [← Matrix.mul_assoc,← cP,Matrix.mul_assoc,← cP,← Matrix.mul_assoc]
    rw [e1,e2,← cQ]
    congr 1 <;> module
  have gW := root_char' (n:=n) (M:=M) hν
  have gP := perK_char a
  have gQ := perK_char b
  have h := diag_half_polMat (W*P*W) (W*Q) (-(Q*W)) ((1/2:ℝ) • (W*W*P+P*(W*W)))
    (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)*(perHat a k*(bareFrequency ν (gridPoint 0 k):ℂ)))
    (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)*perHat b k)
    (fun k => -(perHat b k*(bareFrequency ν (gridPoint 0 k):ℂ)))
    (fun k => ((1/2:ℝ):ℂ)*((bareFrequency ν (gridPoint 0 k):ℂ)*((bareFrequency ν (gridPoint 0 k):ℂ)*perHat a k)+
      perHat a k*((bareFrequency ν (gridPoint 0 k):ℂ)*(bareFrequency ν (gridPoint 0 k):ℂ))))
    (fun k => by simp only [W,P,cAct_mul,gW,gP,cAct_smulv,smul_smul])
    (fun k => by simp only [W,Q,cAct_mul,gW,gQ,cAct_smulv,smul_smul]; congr 1; ring)
    (fun k => by simp only [W,Q,cAct_neg,cAct_mul,gW,gQ,cAct_smulv,smul_smul,neg_smul]; congr 2; ring)
    (fun k => by simp only [W,P,cAct_smul,cAct_add,cAct_mul,gW,gP,cAct_smulv,smul_smul,← add_smul]; congr 1; ring)
  have hR : realMat W P Q=fromBlocks (W*P*W) (W*Q) (-(Q*W)) ((1/2:ℝ) • (W*W*P+P*(W*W))) := rfl
  rw [hX]
  rw [← hR] at h
  rw [h]
  congr 1
  funext β
  rw [perReal_eig hν a b β]
  simp only [Pi.smul_apply,smul_eq_mul]
  have o := pe_orth (n:=n) (M:=M) β β
  simp only [if_true] at o
  rw [show ∑ x,conj (pe β x)*(((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1)*pe β x)=
      ((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1)*∑ x,conj (pe β x)*pe β x by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring,o,mul_one]

/-- **The realization of symmetric products** (exact): with `S_c=\frac12(Φ_cP+PΦ_c)`,
`A(S_{c_E}P_E,S_{c_O}P_O)` is the symmetric product of the position factors with the periodic
realizations, plus commutators of `Ω` and `Ω^2` with the position multipliers. -/
theorem real_sym (W PE PO : Matrix I I ℝ) (cE cO : ℝ → ℝ) :
    let ΦE := posMul (n:=n) (M:=M) cE
    let ΦO := posMul (n:=n) (M:=M) cO
    realMat W ((1/2:ℝ) • (ΦE*PE+PE*ΦE)) ((1/2:ℝ) • (ΦO*PO+PO*ΦO))=
      (1/2:ℝ) • (posJ cE*realMat W PE 0+realMat W PE 0*posJ cE)+
      (1/2:ℝ) • (posJ cO*realMat W 0 PO+realMat W 0 PO*posJ cO)+
      fromBlocks ((1/2:ℝ) • ((W*ΦE-ΦE*W)*PE*W+W*PE*(ΦE*W-W*ΦE))) ((1/2:ℝ) • ((W*ΦO-ΦO*W)*PO))
        ((1/2:ℝ) • (PO*(W*ΦO-ΦO*W))) ((1/4:ℝ) • ((W*W*ΦE-ΦE*(W*W))*PE+PE*(ΦE*(W*W)-W*W*ΦE))) := by
  intro ΦE ΦO
  simp only [realMat,posJ,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,neg_zero,smul_zero,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  congr 1 <;> module

/-! ### A calculus of form bounds with face weights -/

/-- `|⟨x,Xz⟩|≤\frac12\sum ρx^2+\frac12\sum ρz^2`. -/
def FormBd (X : Matrix I I ℝ) (ρ : I → ℝ) : Prop :=
  ∀ x z : I → ℝ,|bil X x z| ≤ (1/2)*∑ l,ρ l*x l^2+(1/2)*∑ l,ρ l*z l^2

/-- The face weights `α+βe^{-(t/2)d}`. -/
def eW (t α β : ℝ) (l : I) : ℝ := α+β*Real.exp (-(t/2)*depthR l)

theorem eW_nonneg {t α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (l : I) : 0 ≤ eW t α β l := by unfold eW; positivity

theorem eW_add (t α β α' β' : ℝ) : (fun l => eW (n:=n) (M:=M) t α β l+eW t α' β' l)=eW t (α+α') (β+β') := by
  funext l; unfold eW; ring

theorem eW_smul (t α β c : ℝ) : (fun l => c*eW (n:=n) (M:=M) t α β l)=eW t (c*α) (c*β) := by
  funext l; unfold eW; ring

theorem fb_add {X Y : Matrix I I ℝ} {ρ ρ' : I → ℝ} (hX : FormBd X ρ) (hY : FormBd Y ρ') :
    FormBd (X+Y) (fun l => ρ l+ρ' l) := by
  intro x z
  rw [bil_add]
  have a := hX x z; have b := hY x z
  simp only [add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans (by linarith)

theorem fb_smul {X : Matrix I I ℝ} {ρ : I → ℝ} (hX : FormBd X ρ) (c : ℝ) :
    FormBd (c • X) (fun l => (abs c)*ρ l) := by
  intro x z
  rw [bil_smul,abs_mul]
  have a := mul_le_mul_of_nonneg_left (hX x z) (abs_nonneg c)
  simp only [mul_assoc,← mul_sum]
  linarith

theorem fb_neg {X : Matrix I I ℝ} {ρ : I → ℝ} (hX : FormBd X ρ) : FormBd (-X) ρ := by
  intro x z
  have : bil (-X) x z=-bil X x z := by rw [← neg_one_smul ℝ X,bil_smul]; ring
  rw [this,abs_neg]; exact hX x z

theorem fb_sub {X Y : Matrix I I ℝ} {ρ ρ' : I → ℝ} (hX : FormBd X ρ) (hY : FormBd Y ρ') :
    FormBd (X-Y) (fun l => ρ l+ρ' l) := by
  rw [sub_eq_add_neg]; exact fb_add hX (fb_neg hY)

theorem fb_transpose {X : Matrix I I ℝ} {ρ : I → ℝ} (hX : FormBd X ρ) : FormBd Xᵀ ρ := by
  intro x z; rw [bil_transpose]; have := hX z x; linarith

theorem fb_mono {X : Matrix I I ℝ} {ρ ρ' : I → ℝ} (hX : FormBd X ρ) (h : ∀ l,ρ l ≤ ρ' l) : FormBd X ρ' := by
  intro x z
  refine (hX x z).trans ?_
  have a : ∑ l,ρ l*x l^2 ≤ ∑ l,ρ' l*x l^2 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _)
  have b : ∑ l,ρ l*z l^2 ≤ ∑ l,ρ' l*z l^2 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _)
  linarith

/-- The constant of moving a face weight through a matrix of decay rate `s≥t`. -/
def mvC (Q s t : ℝ) : ℝ := max (Q*(2*(1+1/(s/2)))^3*(Q*(2*(1+1/(s-t/2)))^3)) 1

theorem one_le_mvC (Q s t : ℝ) : 1 ≤ mvC Q s t := le_max_right _ _

theorem move_vec (W : Matrix I I ℝ) {Q s t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t) (hts : t ≤ s)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x : I → ℝ) :
    ∑ l,eW t α β l*(∑ u,W l u*x u)^2 ≤ mvC Q s t*∑ l,eW t α β l*x l^2 := by
  have hs : 0<s := lt_of_lt_of_le ht hts
  have hA : ∀ l,∑ u,(abs (W l u)) ≤ Q*(2*(1+1/(s/2)))^3 := fun l => row_exp_sum W hQ hs hW l
  have hK : ∀ u,∑ l,eW t α β l*(abs (W l u)) ≤ Q*(2*(1+1/(s-t/2)))^3*eW t α β u := by
    intro u
    have h := weight_move W hQ ht hts hW hα hβ u
    simpa [eW] using h
  have h := weight_conj W (eW t α β) (eW_nonneg hα hβ) hA hK x
  refine h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun l _ => ?_))
  exact mul_nonneg (eW_nonneg hα hβ l) (sq_nonneg _)

theorem fb_mulL {X W : Matrix I I ℝ} {Q s t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t) (hts : t ≤ s)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : FormBd X (eW t α β)) : FormBd (W*X) (eW t (mvC Q s t*α) (mvC Q s t*β)) := by
  intro x z
  have e : bil (W*X) x z=bil X (fun a => ∑ c,Wᵀ a c*x c) z := by
    simp only [bil]; rw [pair_left]; rfl
  rw [e]
  refine (hX _ z).trans ?_
  have m := move_vec Wᵀ hQ ht hts (decay_transpose W hW) hα hβ x
  have hm := one_le_mvC Q s t
  rw [← eW_smul]
  have z0 : 0 ≤ ∑ l,eW t α β l*z l^2 := sum_nonneg fun l _ => mul_nonneg (eW_nonneg hα hβ l) (sq_nonneg _)
  have x0 : 0 ≤ ∑ l,eW t α β l*x l^2 := sum_nonneg fun l _ => mul_nonneg (eW_nonneg hα hβ l) (sq_nonneg _)
  simp only [mul_assoc,← mul_sum]
  nlinarith

theorem fb_mulR {X W : Matrix I I ℝ} {Q s t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t) (hts : t ≤ s)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : FormBd X (eW t α β)) : FormBd (X*W) (eW t (mvC Q s t*α) (mvC Q s t*β)) := by
  have h := fb_transpose (fb_mulL hQ ht hts (decay_transpose W hW) hα hβ (fb_transpose hX))
  rwa [transpose_mul,transpose_transpose,transpose_transpose] at h

theorem fb_blocks {A B C D : Matrix I I ℝ} {ρ : I → ℝ} (hA : FormBd A ρ) (hB : FormBd B ρ)
    (hC : FormBd C ρ) (hD : FormBd D ρ) (y : J → ℝ) : |bil (fromBlocks A B C D) y y| ≤ 2*wsum ρ y := by
  rw [bil_fromBlocks]
  have a := hA (y ∘ Sum.inl) (y ∘ Sum.inl)
  have b := hB (y ∘ Sum.inl) (y ∘ Sum.inr)
  have c := hC (y ∘ Sum.inr) (y ∘ Sum.inl)
  have d := hD (y ∘ Sum.inr) (y ∘ Sum.inr)
  simp only [Function.comp_apply] at a b c d
  unfold wsum
  have t1 := abs_add_le (bil A (y ∘ Sum.inl) (y ∘ Sum.inl)+
    bil B (y ∘ Sum.inl) (y ∘ Sum.inr)+bil C (y ∘ Sum.inr) (y ∘ Sum.inl))
    (bil D (y ∘ Sum.inr) (y ∘ Sum.inr))
  have t2 := abs_add_le (bil A (y ∘ Sum.inl) (y ∘ Sum.inl)+
    bil B (y ∘ Sum.inl) (y ∘ Sum.inr)) (bil C (y ∘ Sum.inr) (y ∘ Sum.inl))
  have t3 := abs_add_le (bil A (y ∘ Sum.inl) (y ∘ Sum.inl))
    (bil B (y ∘ Sum.inl) (y ∘ Sum.inr))
  linarith

theorem eW_mono {t α β α' β' : ℝ} (hα : α ≤ α') (hβ : β ≤ β') (l : I) : eW t α β l ≤ eW t α' β' l := by
  unfold eW; have := Real.exp_pos (-(t/2)*depthR l); nlinarith

theorem fb_opn (X : Matrix I I ℝ) : FormBd X (fun _ => ‖X‖) := by
  intro x z; have := opn_bil X x z; simp only [← mul_sum]; linarith

theorem fb_face (X : Matrix I I ℝ) {L s : ℝ} (hs : 0<s) (hL : 0 ≤ L)
    (hX : ∀ x y,|X x y| ≤ L*Real.exp (-s*faceDist x y)) :
    FormBd X (fun l => L*faceC s*Real.exp (-s*faceDepth l)) := by
  intro x z; have := face_form X hs hL hX x z; simp only [mul_assoc,← mul_sum] at this ⊢; linarith

theorem face_le_eW {s t : ℝ} (hts : t/2 ≤ s) {c : ℝ} (hc : 0 ≤ c) (l : I) :
    c*Real.exp (-s*faceDepth l) ≤ eW t 0 c l := by
  unfold eW
  have e : (faceDepth l:ℝ)=depthR l := rfl
  rw [zero_add,e]
  have h0 : 0 ≤ depthR l := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc

/-- The midpoint deviation `E_c(f)-S_c(f)` as a form bound. -/
theorem fb_mid {L c0 F1 t : ℝ} {R : ℕ} (hL : 0 ≤ L) (hR : 2*R<n+1) (ht : 0<t) {c : ℝ → ℝ}
    {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) (w : GoodWrap (n:=n) F1 f) :
    FormBd (midK n c f-symK (n:=n) (M:=M) c f) (eW t (L*R/(2*n)*F1) (c0*F1*Real.exp (t*R))) := by
  intro x z
  have h := sym_mid_form hL g.1 g.2.1 hR g.2.2.1 g.2.2.2.1 g.2.2.2.2 w.1 w.2 ht x z
  have e : ∀ v : I → ℝ,∑ l,eW t (L*R/(2*n)*F1) (c0*F1*Real.exp (t*R)) l*v l^2=
      L*R/(2*n)*F1*∑ l,v l^2+c0*F1*∑ l,rhoF t R l*v l^2 := by
    intro v; simp only [eW,rhoF,add_mul,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun l _ => by ring
  have e2 : bil (midK n c f-symK (n:=n) (M:=M) c f) x z=
      ∑ l,∑ l',x l*(midK n c f-(1/2:ℝ) • (posMul c*perK (wrapP f)+perK (wrapP f)*posMul c) : Matrix I I ℝ) l l'*z l' := rfl
  rw [e2,e,e]; linarith

/-- A commutator with a position multiplier, followed by `P`, as a form bound with the weight `ρ_0`. -/
theorem fb_comm (W P : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) {A K : ℝ} (hA : ∀ l,∑ u,(abs (P l u)) ≤ A)
    (hK : ∀ u,∑ l,rho0 t l*(abs (P l u)) ≤ K*rho0 t u) :
    let k := L/n*(Q*(2*(1+1/(t/2)))^3)*max (A*K) 1
    FormBd ((W*posMul c-posMul c*W)*P) (eW t (k*(2/t)) (k*(n+1))) := by
  intro k x z
  have h := posComm_mul_form W P hQ ht hW hL hc hA hK x z
  have hk0 : 0 ≤ L/n*(Q*(2*(1+1/(t/2)))^3) := by positivity
  have e : ∀ v : I → ℝ,∑ l,eW t (k*(2/t)) (k*(n+1)) l*v l^2=k*∑ l,rho0 t l*v l^2 := by
    intro v; rw [mul_sum]; exact sum_congr rfl fun l _ => by simp only [eW,rho0]; ring
  have x0 : 0 ≤ ∑ l,rho0 t l*x l^2 := sum_nonneg fun l _ => mul_nonneg (rho0_nonneg ht l) (sq_nonneg _)
  have z0 : 0 ≤ ∑ l,rho0 t l*z l^2 := sum_nonneg fun l _ => mul_nonneg (rho0_nonneg ht l) (sq_nonneg _)
  have m1 : A*K ≤ max (A*K) 1 := le_max_left _ _
  have m2 : 1 ≤ max (A*K) 1 := le_max_right _ _
  have e2 : bil ((W*posMul c-posMul c*W)*P) x z=∑ l,∑ l',x l*((W*posMul c-posMul c*W)*P : Matrix I I ℝ) l l'*z l' := rfl
  rw [e2,e,e]
  refine h.trans ?_
  simp only [k]
  have a1 : A*K*∑ l,rho0 t l*z l^2 ≤ max (A*K) 1*∑ l,rho0 t l*z l^2 := mul_le_mul_of_nonneg_right m1 z0
  have a2 : ∑ l,rho0 t l*x l^2 ≤ max (A*K) 1*∑ l,rho0 t l*x l^2 := le_mul_of_one_le_left x0 m2
  nlinarith [mul_le_mul_of_nonneg_left a1 hk0,mul_le_mul_of_nonneg_left a2 hk0]

theorem realMat_add (W E O E' O' : Matrix I I ℝ) :
    realMat W (E+E') (O+O')=realMat W E O+realMat W E' O' := by
  simp only [realMat,fromBlocks_add,Matrix.mul_add,Matrix.add_mul,neg_add,smul_add]
  congr 1; abel

theorem wsum_add' (ρ ρ' : I → ℝ) (y : J → ℝ) : wsum (fun l => ρ l+ρ' l) y=wsum ρ y+wsum ρ' y := by
  simp only [wsum,add_mul,sum_add_distrib]; ring

theorem fb_scale {X : Matrix I I ℝ} {ρ : I → ℝ} (hρ : ∀ l,0 ≤ ρ l) (hX : FormBd X ρ) {c : ℝ} (hc : |c| ≤ 1) :
    FormBd (c • X) ρ :=
  fb_mono (fb_smul hX c) fun l => by nlinarith [hρ l,abs_nonneg c]

theorem fb_half {X Y : Matrix I I ℝ} {ρ : I → ℝ} (hρ : ∀ l,0 ≤ ρ l) (hX : FormBd X ρ) (hY : FormBd Y ρ)
    {c : ℝ} (hc : 2*|c| ≤ 1) : FormBd (c • (X+Y)) ρ :=
  fb_mono (fb_smul (fb_add hX hY) c) fun l => by nlinarith [hρ l,abs_nonneg c]

/-- One-leg conditions on a translation-invariant kernel matrix (row sums, `ρ_0`-weighted columns). -/
def PGood (t A K : ℝ) (P : Matrix I I ℝ) : Prop :=
  (∀ l,∑ u,(abs (P l u)) ≤ A) ∧ ∀ u,∑ l,rho0 t l*(abs (P l u)) ≤ K*rho0 t u

/-- **The realization against the readout, bare root, zeroth order** (directional.tex, realization:
"the kernels can be moved past position multipliers"): for midpoint kernels, the realization
`A(E_{c_E}f_E,E_{c_O}f_O)` with the bare periodic root differs from `[a]`, the symmetric product of the
positions with the sampled `Ω^2\hat f_E-isΩ\hat f_O`, by `O(R/n)+O(1/n)` and face weights. -/
theorem zero_bare {ν : ℝ} (hν : 0<ν) {R : ℕ} (hR : 2*R<n+1) {fE fO : ℤ → Face M → ℝ} {cE cO : ℝ → ℝ}
    {L c0 F1 t s Q Q2 A K : ℝ} (hL : 0 ≤ L) (ht : 0<t) (hts : t ≤ s) (hQ : 0 ≤ Q) (hQ2 : 0 ≤ Q2)
    (gE : GoodMid (n:=n) L c0 R F1 cE fE) (gO : GoodMid (n:=n) L c0 R F1 cO fO)
    (wE : GoodWrap (n:=n) F1 fE) (wO : GoodWrap (n:=n) F1 fO)
    (hWs : ∀ i j,|bareRoot ν n M i j| ≤ Q*Real.exp (-s*torusSteps i j))
    (hWt : ∀ i j,|bareRoot ν n M i j| ≤ Q2*Real.exp (-t*torusSteps i j))
    (hW2 : ∀ i j,|(bareRoot ν n M*bareRoot ν n M) i j| ≤ Q2*Real.exp (-t*torusSteps i j))
    (pE : PGood t A K (perK (n:=n) (M:=M) (wrapP fE))) (pE' : PGood t A K (perK (n:=n) (M:=M) (wrapP fE))ᵀ)
    (pO : PGood t A K (perK (n:=n) (M:=M) (wrapP fO))) (pO' : PGood t A K (perK (n:=n) (M:=M) (wrapP fO))ᵀ)
    (y : J → ℝ) :
    let σE : SlabGrid n M × Bool → ℂ := fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1
    let σO : SlabGrid n M × Bool → ℂ := fun β =>
      -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1)
    let m := mvC Q s t
    let k := L/n*(Q2*(2*(1+1/(t/2)))^3)*max (A*K) 1
    |bil (realMat (bareRoot ν n M) (midK n cE fE) (midK n cO fO)) y y-
        bil ((1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE)+(1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO)) y y| ≤
      2*wsum (eW t (m^2*(L*R/(2*n)*F1)+m*(k*(2/t))) (m^2*(c0*F1*Real.exp (t*R))+m*(k*(n+1)))) y := by
  intro σE σO m k
  set W := bareRoot ν n M
  set PE := perK (n:=n) (M:=M) (wrapP fE)
  set PO := perK (n:=n) (M:=M) (wrapP fO)
  set ΦE := posMul (n:=n) (M:=M) cE
  set ΦO := posMul (n:=n) (M:=M) cO
  have hWsym : Wᵀ=W := bare_root_symm hν
  have hm1 : 1 ≤ m := one_le_mvC Q s t
  have hF1 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (gE.2.2.2.1 (Classical.arbitrary I))
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (gE.2.1 0)
  have hk : 0 ≤ k := by positivity
  set aM := L*R/(2*n)*F1
  set bM := c0*F1*Real.exp (t*R)
  have haM : 0 ≤ aM := by positivity
  have hbM : 0 ≤ bM := by positivity
  set kc := k*(2/t)
  set kd := k*(n+1)
  have hkc : 0 ≤ kc := by positivity
  have hkd : 0 ≤ kd := by positivity
  -- the decomposition
  set dE := midK n cE fE-symK (n:=n) (M:=M) cE fE
  set dO := midK n cO fO-symK (n:=n) (M:=M) cO fO
  have hsplit : realMat W (midK n cE fE) (midK n cO fO)=realMat W dE dO+
      realMat W ((1/2:ℝ) • (ΦE*PE+PE*ΦE)) ((1/2:ℝ) • (ΦO*PO+PO*ΦO)) := by
    rw [← realMat_add]; congr 1 <;> exact (sub_add_cancel _ _).symm
  have hsym := real_sym (n:=n) (M:=M) W PE PO cE cO
  simp only at hsym
  have hE0 : realMat W PE 0=polMat σE := by
    have h := per_real_polMat (n:=n) (M:=M) hν (wrapP fE) (fun _ => 0)
    rw [perK_zero'] at h
    rw [h]; congr 1; funext β; simp [σE,perHat]
  have hO0 : realMat W 0 PO=polMat σO := by
    have h := per_real_polMat (n:=n) (M:=M) hν (fun _ => 0) (wrapP fO)
    rw [perK_zero'] at h
    rw [h]; congr 1; funext β; simp [σO,perHat]
  rw [hE0,hO0] at hsym
  rw [hsplit,hsym]
  set Rd := (1/2:ℝ) • (posJ cE*polMat σE+polMat σE*posJ cE)+(1/2:ℝ) • (posJ cO*polMat σO+polMat σO*posJ cO)
  set Cm := fromBlocks ((1/2:ℝ) • ((W*ΦE-ΦE*W)*PE*W+W*PE*(ΦE*W-W*ΦE))) ((1/2:ℝ) • ((W*ΦO-ΦO*W)*PO))
        ((1/2:ℝ) • (PO*(W*ΦO-ΦO*W))) ((1/4:ℝ) • ((W*W*ΦE-ΦE*(W*W))*PE+PE*(ΦE*(W*W)-W*W*ΦE)))
  rw [bil_add,bil_add]
  have e : bil (realMat W dE dO) y y+(bil Rd y y+bil Cm y y)-bil Rd y y=bil (realMat W dE dO) y y+bil Cm y y := by ring
  rw [e]
  -- the deviation blocks
  set ρ1 := eW (n:=n) (M:=M) t (m^2*aM) (m^2*bM)
  have hρ1 : ∀ l,0 ≤ ρ1 l := eW_nonneg (by positivity) (by positivity)
  have fE' : FormBd dE (eW t aM bM) := fb_mid hL hR ht gE wE
  have fO' : FormBd dO (eW t aM bM) := fb_mid hL hR ht gO wO
  have q1 : ∀ a : ℝ,0 ≤ a → m*a ≤ m^2*a := fun a ha => by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (zero_le_one.trans hm1) ha); nlinarith
  have q0 : ∀ a : ℝ,0 ≤ a → a ≤ m*a := fun a ha => le_mul_of_one_le_left ha hm1
  have up1 : ∀ {X : Matrix I I ℝ},FormBd X (eW t (m*aM) (m*bM)) → FormBd X ρ1 := fun h =>
    fb_mono h fun l => eW_mono (q1 _ haM) (q1 _ hbM) l
  have up2 : ∀ {X : Matrix I I ℝ},FormBd X (eW t (m*(m*aM)) (m*(m*bM))) → FormBd X ρ1 := fun h =>
    fb_mono h fun l => eW_mono (le_of_eq (by ring)) (le_of_eq (by ring)) l
  have bA : FormBd (W*dE*W) ρ1 := up2 (fb_mulR hQ ht hts hWs (by positivity) (by positivity)
    (fb_mulL hQ ht hts hWs haM hbM fE'))
  have bB : FormBd (W*dO) ρ1 := up1 (fb_mulL hQ ht hts hWs haM hbM fO')
  have bC : FormBd (-(dO*W)) ρ1 := fb_neg (up1 (fb_mulR hQ ht hts hWs haM hbM fO'))
  have bD : FormBd ((1/2:ℝ) • (W*W*dE+dE*(W*W))) ρ1 := by
    refine fb_half hρ1 ?_ ?_ (by norm_num [abs_of_pos])
    · rw [Matrix.mul_assoc]; exact up2 (fb_mulL hQ ht hts hWs (by positivity) (by positivity)
        (fb_mulL hQ ht hts hWs haM hbM fE'))
    · rw [← Matrix.mul_assoc]; exact up2 (fb_mulR hQ ht hts hWs (by positivity) (by positivity)
        (fb_mulR hQ ht hts hWs haM hbM fE'))
  have d1 := fb_blocks bA bB bC bD y
  -- the commutator blocks
  set ρ2 := eW (n:=n) (M:=M) t (m*kc) (m*kd)
  have hρ2 : ∀ l,0 ≤ ρ2 l := eW_nonneg (by positivity) (by positivity)
  have cW : ∀ P,PGood t A K P → FormBd ((W*ΦE-ΦE*W)*P) (eW t kc kd) := fun P hP =>
    fb_comm W P hQ2 ht hWt hL gE.1 hP.1 hP.2
  have cWO : ∀ P,PGood t A K P → FormBd ((W*ΦO-ΦO*W)*P) (eW t kc kd) := fun P hP =>
    fb_comm W P hQ2 ht hWt hL gO.1 hP.1 hP.2
  have cW2 : ∀ P,PGood t A K P → FormBd ((W*W*ΦE-ΦE*(W*W))*P) (eW t kc kd) := fun P hP =>
    fb_comm (W*W) P hQ2 ht hW2 hL gE.1 hP.1 hP.2
  have up3 : ∀ {X : Matrix I I ℝ},FormBd X (eW t kc kd) → FormBd X ρ2 := fun h =>
    fb_mono h fun l => eW_mono (q0 _ hkc) (q0 _ hkd) l
  have hΦE : ΦEᵀ=ΦE := posMul_tr cE
  have hΦO : ΦOᵀ=ΦO := posMul_tr cO
  have tr1 : W*PE*(ΦE*W-W*ΦE)=((W*ΦE-ΦE*W)*PEᵀ*W)ᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,transpose_sub,transpose_mul,transpose_mul,hWsym,hΦE,
      Matrix.mul_assoc]
  have tr2 : PO*(W*ΦO-ΦO*W)=-((W*ΦO-ΦO*W)*POᵀ)ᵀ := by
    rw [transpose_mul,transpose_transpose,transpose_sub,transpose_mul,transpose_mul,hWsym,hΦO,← Matrix.mul_neg,
      neg_sub]
  have hW2s : (W*W)ᵀ=W*W := by rw [transpose_mul,hWsym]
  have tr3 : PE*(ΦE*(W*W)-W*W*ΦE)=((W*W*ΦE-ΦE*(W*W))*PEᵀ)ᵀ := by
    simp only [transpose_mul,transpose_sub,transpose_transpose,hWsym,hΦE,Matrix.mul_assoc]
  have mR : ∀ {X : Matrix I I ℝ},FormBd X (eW t kc kd) → FormBd (X*W) ρ2 := fun h =>
    fb_mulR hQ ht hts hWs hkc hkd h
  have cA : FormBd ((1/2:ℝ) • ((W*ΦE-ΦE*W)*PE*W+W*PE*(ΦE*W-W*ΦE))) ρ2 := by
    refine fb_half hρ2 (mR (cW PE pE)) ?_ (by norm_num [abs_of_pos])
    rw [tr1]; exact fb_transpose (mR (cW _ pE'))
  have cB : FormBd ((1/2:ℝ) • ((W*ΦO-ΦO*W)*PO)) ρ2 := fb_scale hρ2 (up3 (cWO PO pO)) (by norm_num [abs_of_pos])
  have cC : FormBd ((1/2:ℝ) • (PO*(W*ΦO-ΦO*W))) ρ2 := by
    rw [tr2]; exact fb_scale hρ2 (fb_neg (fb_transpose (up3 (cWO _ pO')))) (by norm_num [abs_of_pos])
  have cD : FormBd ((1/4:ℝ) • ((W*W*ΦE-ΦE*(W*W))*PE+PE*(ΦE*(W*W)-W*W*ΦE))) ρ2 := by
    refine fb_half hρ2 (up3 (cW2 PE pE)) ?_ (by norm_num [abs_of_pos])
    rw [tr3]; exact fb_transpose (up3 (cW2 _ pE'))
  have d2 := fb_blocks cA cB cC cD y
  have ew : eW (n:=n) (M:=M) t (m^2*aM+m*kc) (m^2*bM+m*kd)=fun l => ρ1 l+ρ2 l := by
    rw [eW_add]
  rw [ew,wsum_add']
  have hr : realMat W dE dO=fromBlocks (W*dE*W) (W*dO) (-(dO*W)) ((1/2:ℝ) • (W*W*dE+dE*(W*W))) := rfl
  rw [hr]
  exact (abs_add_le _ _).trans (by linarith)

end
end SlabHeat3D
