import SlabHeat3D.M4Ret2Frz

/-!
# M4, le:dir-return second line: the far conditions of the frozen pieces

directional.tex, proof of le:dir-return: the frozen pieces `P_r` are built on the free root; against the
periodic pieces built on the bare root they differ only near the faces, because the free root differs from
the bare root by a face-local matrix (growing.tex, the face part of `F_0-\Omega`) and the midpoint kernel
from the periodic kernel only on corner pairs. Face-local matrices `FLoc` are closed under products with
torus-local matrices `TLoc` (`floc_tloc_mul`, `tloc_floc_mul`); a difference of triple products with
face-local factor differences is face-local (`floc_triple`); a face-local matrix is small on the far
columns (`floc_far`), and a torus-local one has small far-from-near blocks (`tloc_cut`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
set_option linter.unusedSectionVars false
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "FI" => farM (faceDepth (n:=n) (M:=M))

/-- Face-local entries. -/
def FLoc (X : Matrix I I ℝ) (Q μ : ℝ) : Prop := ∀ x y,|X x y| ≤ Q*Real.exp (-μ*(faceDist x y:ℝ))

/-- The face-sum constant. -/
def nF (s : ℝ) : ℝ := 4*(1+1/s)*(2*(1+1/s))^2

/-- The torus-sum constant. -/
def nT (s : ℝ) : ℝ := 2*(2*(1+1/s))^3

theorem nF_nonneg {s : ℝ} (hs : 0<s) : 0 ≤ nF s := by unfold nF; positivity
theorem nT_nonneg {s : ℝ} (hs : 0<s) : 0 ≤ nT s := by unfold nT; positivity

theorem layer_vm_le (x y : Fin (n+1)) : (zN (y-x)).valMinAbs.natAbs ≤ ((y.val:ℤ)-x.val).natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  have hx := x.isLt; have hy := y.isLt
  change min (y-x).val (n+1-(y-x).val) ≤ _
  rw [Fin.sub_def]
  simp only
  by_cases h : x.val ≤ y.val
  · have : (n+1-x.val+y.val)%(n+1)=y.val-x.val := by
      rw [show n+1-x.val+y.val=(y.val-x.val)+(n+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · have : (n+1-x.val+y.val)%(n+1)=n+1-x.val+y.val := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega

theorem torus_le_slab (x y : I) : (torusSteps x y:ℝ) ≤ slabDistance x y := by
  rw [torusSteps_eq]
  have := layer_vm_le x.1 y.1
  have h : (((zN (y.1-x.1)).valMinAbs.natAbs:ℕ):ℝ) ≤ ((((y.1.val:ℤ)-x.1.val).natAbs:ℕ):ℝ) := by exact_mod_cast this
  unfold slabDistance slabSteps trd
  push_cast at h ⊢
  linarith

theorem trd_le_torus (x y : I) : (trd x y:ℝ) ≤ torusSteps x y := by
  rw [torusSteps_eq]; have : (0:ℝ) ≤ ((zN (y.1-x.1)).valMinAbs.natAbs:ℕ) := Nat.cast_nonneg _; linarith

theorem depthT_lip (x y : I) : (faceDepth y:ℝ) ≤ faceDepth x+torusSteps x y := by
  rw [torusSteps_eq]
  have lip : faceDepth y ≤ faceDepth x+(zN (y.1-x.1)).valMinAbs.natAbs := vm_depth_lip x.1 y.1
  have : (faceDepth y:ℝ) ≤ faceDepth x+((zN (y.1-x.1)).valMinAbs.natAbs:ℕ) := by exact_mod_cast lip
  have : (0:ℝ) ≤ trd x y := Nat.cast_nonneg _
  linarith

theorem face_tri1 (x y z : I) : (faceDist x z:ℝ) ≤ faceDist x y+torusSteps y z := by
  have lip : faceDepth z ≤ faceDepth y+(zN (z.1-y.1)).valMinAbs.natAbs := vm_depth_lip y.1 z.1
  have h1 : (faceDepth z:ℝ) ≤ faceDepth y+((zN (z.1-y.1)).valMinAbs.natAbs:ℕ) := by exact_mod_cast lip
  have h2 : (trd x z:ℝ) ≤ trd x y+trd y z := by exact_mod_cast trd_tri x y z
  unfold faceDist; push_cast
  rw [torusSteps_eq]
  push_cast at h1 ⊢
  linarith

theorem faceDepth_le (x y : I) : (faceDepth y:ℝ) ≤ faceDist x y := by
  unfold faceDist; push_cast
  have : (0:ℝ) ≤ faceDepth x := Nat.cast_nonneg _
  have : (0:ℝ) ≤ trd x y := Nat.cast_nonneg _
  linarith

theorem floc_nonneg' {X : Matrix I I ℝ} {Q μ : ℝ} (hX : FLoc X Q μ) (x : I) : 0 ≤ Q := by
  have h := (abs_nonneg _).trans (hX x x)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

theorem floc_mono {X : Matrix I I ℝ} {Q μ μ' Q' : ℝ} (hX : FLoc X Q μ) (hQ : 0 ≤ Q') (hQQ : Q ≤ Q') (hμ : μ' ≤ μ) :
    FLoc X Q' μ' := fun a b => by
  refine (hX a b).trans ?_
  have : 0 ≤ (faceDist a b:ℝ) := Nat.cast_nonneg _
  exact mul_le_mul hQQ (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le hQ

theorem floc_tr {X : Matrix I I ℝ} {Q μ : ℝ} (hX : FLoc X Q μ) : FLoc Xᵀ Q μ := fun a b => by
  rw [transpose_apply,faceDist_symm]; exact hX b a

theorem floc_add {X Y : Matrix I I ℝ} {P Q μ : ℝ} (hX : FLoc X P μ) (hY : FLoc Y Q μ) : FLoc (X+Y) (P+Q) μ := fun a b => by
  rw [add_apply]; refine (abs_add_le _ _).trans ?_; have := hX a b; have := hY a b; nlinarith

theorem floc_sub {X Y : Matrix I I ℝ} {P Q μ : ℝ} (hX : FLoc X P μ) (hY : FLoc Y Q μ) : FLoc (X-Y) (P+Q) μ := fun a b => by
  rw [sub_apply]; refine (abs_sub _ _).trans ?_; have := hX a b; have := hY a b; nlinarith

theorem floc_smul {X : Matrix I I ℝ} {Q μ : ℝ} (c : ℝ) (hX : FLoc X Q μ) : FLoc (c • X) (abs c*Q) μ := fun a b => by
  rw [smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX a b) (abs_nonneg c)

theorem floc_neg {X : Matrix I I ℝ} {Q μ : ℝ} (hX : FLoc X Q μ) : FLoc (-X) Q μ := fun a b => by
  rw [neg_apply,abs_neg]; exact hX a b

/-- **Face-local times torus-local is face-local.** -/
theorem floc_tloc_mul {X Y : Matrix I I ℝ} {P Q μ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hX : FLoc X P μ) (hY : TLoc id id Y Q μ) : FLoc (X*Y) (P*Q*nF (μ/2)) (μ/2) := fun a c =>
  prod_decay X Y (fun a b => (faceDist a b:ℝ)) (fun b c => (torusSteps b c:ℝ)) (fun a c => (faceDist a c:ℝ))
    hP hQ hμ.le hX (fun b c => hY b c) (fun _ _ => Nat.cast_nonneg _) (fun a b c => face_tri1 a b c)
    (fun a => face_sum (by positivity) a) a c

theorem tloc_floc_mul {X Y : Matrix I I ℝ} {P Q μ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hX : TLoc id id X P μ) (hY : FLoc Y Q μ) : FLoc (X*Y) (Q*P*nF (μ/2)) (μ/2) := by
  have h := floc_tr (floc_tloc_mul hQ hP hμ (floc_tr hY) (tloc_tr hX))
  rwa [transpose_mul,transpose_transpose,transpose_transpose] at h

theorem tloc_mul' {X Y : Matrix I I ℝ} {P Q μ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hX : TLoc id id X P μ) (hY : TLoc id id Y Q μ) : TLoc id id (X*Y) (P*Q*nT (μ/2)) (μ/2) :=
  tloc_mul hP hQ hμ hX hY fun x => sumI_exp x (by positivity)

theorem tloc_one' {μ : ℝ} (hμ : 0 ≤ μ) : TLoc id id (1 : Matrix I I ℝ) 1 μ := fun a b => by
  rw [one_apply]
  split_ifs with h
  · subst h; simp [torusSteps,tnorm]
  · rw [abs_zero]; positivity

/-- The constant of `floc_triple`. -/
def cTri (μ : ℝ) : ℝ := 2*nT (μ/2)*nF (μ/4)+nF (μ/2)*nF (μ/4)

/-- **A difference of triple products with face-local factor differences is face-local.** -/
theorem floc_triple {X Y Z X' Y' Z' : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hY : TLoc id id Y Q μ) (hZ : TLoc id id Z Q μ) (hX' : TLoc id id X' Q μ) (hY' : TLoc id id Y' Q μ)
    (dX : FLoc (X-X') Q μ) (dY : FLoc (Y-Y') Q μ) (dZ : FLoc (Z-Z') Q μ) :
    FLoc (X*Y*Z-X'*Y'*Z') (Q^3*cTri μ) (μ/4) := by
  have hμ2 : 0<μ/2 := by positivity
  have e : X*Y*Z-X'*Y'*Z'=(X-X')*(Y*Z)+X'*((Y-Y')*Z)+X'*Y'*(Z-Z') := by noncomm_ring
  rw [e]
  have nT0 := nT_nonneg hμ2
  have nF0 := nF_nonneg hμ2
  have nF1 := nF_nonneg (show 0<μ/2/2 by positivity)
  have t1 := floc_tloc_mul hQ (by positivity) hμ2 (floc_mono dX hQ le_rfl (by linarith)) (tloc_mul' hQ hQ hμ hY hZ)
  have t2 := tloc_floc_mul hQ (by positivity) hμ2 (tloc_mono hX' hQ le_rfl (by linarith))
    (floc_tloc_mul hQ hQ hμ dY hZ)
  have t3 := floc_tloc_mul (P:=Q) (Q:=Q*Q*nT (μ/2)) hQ (by positivity) hμ2
    (floc_mono (floc_tr dZ) hQ le_rfl (by linarith)) (tloc_tr (tloc_mul' hQ hQ hμ hX' hY'))
  have t3' := floc_tr t3
  rw [transpose_mul,transpose_transpose,transpose_transpose] at t3'
  have h := floc_add (floc_add t1 t2) t3'
  rw [show μ/2/2=μ/4 by ring] at h
  have n4 := nF_nonneg (show 0<μ/4 by positivity)
  refine floc_mono h (by unfold cTri; positivity) (le_of_eq ?_) le_rfl
  unfold cTri; ring

/-- **A face-local matrix is small on the far columns.** -/
theorem floc_far {X : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ) (hX : FLoc X Q μ) (k : ℕ) :
    ‖X*FI k‖ ≤ Q*Real.exp (-(μ/2)*k)*nF (μ/2) :=
  face_cut X faceDepth (fun a b => (faceDist a b:ℝ)) hQ hμ.le (nF_nonneg (by positivity)) hX
    (fun a b => faceDepth_le a b) (fun a => face_sum (by positivity) a) (fun b => face_sum' (by positivity) b) k

/-- **A torus-local matrix has small far-from-near blocks.** -/
theorem tloc_cut {X : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ) (hX : TLoc id id X Q μ) (k' k : ℕ) :
    ‖((1:Matrix I I ℝ)-FI k')*X*FI k‖ ≤ Q*Real.exp (-(μ/2)*((k:ℝ)-k'))*nT (μ/2) :=
  local_cut X faceDepth faceDepth (fun a b => (torusSteps a b:ℝ)) hQ hμ.le (nT_nonneg (by positivity))
    (fun a b => hX a b) (fun a b => by have := depthT_lip a b; linarith)
    (fun a => sumI_exp a (by positivity))
    (fun b => by simpa only [torusSteps_symm _ b] using sumI_exp b (show 0<μ/2 by positivity)) k' k

/-- **A torus-local matrix vanishing off corner pairs is face-local.** -/
theorem floc_corner {X : Matrix I I ℝ} {Q μ : ℝ} {R : ℕ} (hQ : 0 ≤ Q) (hμ : 0 ≤ μ) (hX : TLoc id id X Q μ)
    (hc : ∀ x y,X x y ≠ 0 → faceDepth x ≤ R ∧ faceDepth y ≤ R) : FLoc X (Q*Real.exp (2*μ*R)) μ := fun x y => by
  by_cases h : X x y=0
  · rw [h,abs_zero]; positivity
  obtain ⟨h1,h2⟩ := hc x y h
  refine (hX x y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  rw [← Real.exp_add,Real.exp_le_exp]
  have := trd_le_torus x y
  have a1 : (faceDepth x:ℝ) ≤ R := by exact_mod_cast h1
  have a2 : (faceDepth y:ℝ) ≤ R := by exact_mod_cast h2
  unfold faceDist; push_cast
  simp only [id]
  nlinarith

theorem floc_double {X Y X' Y' : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hY : TLoc id id Y Q μ) (hX' : TLoc id id X' Q μ) (dX : FLoc (X-X') Q μ) (dY : FLoc (Y-Y') Q μ) :
    FLoc (X*Y-X'*Y') (2*(Q*Q*nF (μ/2))) (μ/2) := by
  have e : X*Y-X'*Y'=(X-X')*Y+X'*(Y-Y') := by noncomm_ring
  rw [e]
  have h := floc_add (floc_tloc_mul hQ hQ hμ dX hY) (tloc_floc_mul hQ hQ hμ hX' dY)
  exact floc_mono h (by have := nF_nonneg (show 0<μ/2 by positivity); positivity) (le_of_eq (by ring)) le_rfl

theorem farP_blocks (k : ℕ) : farP (n:=n) (M:=M) k=fromBlocks (FI k) 0 0 (FI k) := by
  rw [farM,fromBlocks_diagonal]
  unfold farP
  congr 1
  funext z; rcases z with z|z <;> rfl

theorem fb_far (A B C D : Matrix I I ℝ) (k : ℕ) :
    ‖(fromBlocks A B C D : Matrix J J ℝ)*farP k‖ ≤ ‖A*FI k‖+‖B*FI k‖+‖C*FI k‖+‖D*FI k‖ := by
  rw [farP_blocks,fromBlocks_multiply]
  simp only [Matrix.mul_zero,add_zero,zero_add]
  exact fromBlocks_norm_le _ _ _ _

theorem fb_cut (A B C D : Matrix I I ℝ) (k' k : ℕ) :
    ‖((1:Matrix J J ℝ)-farP k')*(fromBlocks A B C D : Matrix J J ℝ)*farP k‖ ≤
      ‖((1:Matrix I I ℝ)-FI k')*A*FI k‖+‖((1:Matrix I I ℝ)-FI k')*B*FI k‖+
        ‖((1:Matrix I I ℝ)-FI k')*C*FI k‖+‖((1:Matrix I I ℝ)-FI k')*D*FI k‖ := by
  rw [farP_blocks,farP_blocks,← fromBlocks_one,fromBlocks_sub',fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,sub_zero,zero_sub]
  exact fromBlocks_norm_le _ _ _ _

/-- The block constant of the far bound. -/
def cFar (Q μ : ℝ) : ℝ := Q^3*cTri μ+2*(Q*Q*nF (μ/2))

/-- The block constant of the cut bound. -/
def cCut (Q μ : ℝ) : ℝ := Q*Q*nT (μ/2)*Q*nT (μ/4)+Q*Q*nT (μ/2)

theorem cTri_nonneg {μ : ℝ} (hμ : 0<μ) : 0 ≤ cTri μ := by
  have := nT_nonneg (show 0<μ/2 by positivity)
  have := nF_nonneg (show 0<μ/2 by positivity)
  have := nF_nonneg (show 0<μ/4 by positivity)
  unfold cTri; positivity

/-- **The realization on the free root against the realization on the bare root is small on the
far columns**, when the roots and the kernels differ by face-local matrices. -/
theorem realMat_far {F W E O E' O' : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hF : TLoc id id F Q μ) (hW : TLoc id id W Q μ) (hE : TLoc id id E Q μ) (hE' : TLoc id id E' Q μ)
    (hO : TLoc id id O Q μ) (hO' : TLoc id id O' Q μ)
    (dF : FLoc (F-W) Q μ) (dE : FLoc (E-E') Q μ) (dO : FLoc (O-O') Q μ) (k : ℕ) :
    ‖(realMat F E O-realMat W E' O')*farP k‖ ≤ 4*(cFar Q μ*Real.exp (-(μ/8)*k)*nF (μ/8)) := by
  have c0 := cTri_nonneg hμ
  have n2 := nF_nonneg (show 0<μ/2 by positivity)
  have hC : 0 ≤ cFar Q μ := by unfold cFar; positivity
  have hQ3 : 0 ≤ Q^3*cTri μ := by positivity
  have hQ2 : 0 ≤ 2*(Q*Q*nF (μ/2)) := by positivity
  have le3 : Q^3*cTri μ ≤ cFar Q μ := by unfold cFar; linarith
  have le2 : 2*(Q*Q*nF (μ/2)) ≤ cFar Q μ := by unfold cFar; linarith
  have e : realMat F E O-realMat W E' O'=fromBlocks (F*E*F-W*E'*W) (F*O-W*O') (-(O*F-O'*W))
      ((1/2:ℝ) • ((F*F*E-W*W*E')+(E*F*F-E'*W*W))) := by
    simp only [realMat,fromBlocks_sub']
    congr 1
    · abel
    · rw [← smul_sub]; congr 1; simp only [Matrix.mul_assoc]; abel
  rw [e]
  refine (fb_far _ _ _ _ k).trans ?_
  have fA : FLoc (F*E*F-W*E'*W) (cFar Q μ) (μ/4) :=
    floc_mono (floc_triple hQ hμ hE hF hW hE' dF dE dF) hC le3 le_rfl
  have fB : FLoc (F*O-W*O') (cFar Q μ) (μ/4) :=
    floc_mono (floc_double hQ hμ hO hW dF dO) hC le2 (by linarith)
  have fC : FLoc (-(O*F-O'*W)) (cFar Q μ) (μ/4) :=
    floc_neg (floc_mono (floc_double hQ hμ hF hO' dO dF) hC le2 (by linarith))
  have fD : FLoc ((1/2:ℝ) • ((F*F*E-W*W*E')+(E*F*F-E'*W*W))) (cFar Q μ) (μ/4) := by
    have h := floc_smul (1/2:ℝ) (floc_add (floc_triple hQ hμ hF hE hW hW dF dF dE)
      (floc_triple hQ hμ hF hF hE' hW dE dF dF))
    refine floc_mono h hC ?_ le_rfl
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith
  have g := fun (X : Matrix I I ℝ) (h : FLoc X (cFar Q μ) (μ/4)) => floc_far hC (show 0<μ/4 by positivity) h k
  have gA := g _ fA; have gB := g _ fB; have gC := g _ fC; have gD := g _ fD
  rw [show μ/4/2=μ/8 by ring] at gA gB gC gD
  linarith

/-- **The far-from-near blocks of the realization are small.** -/
theorem realMat_cut {F E O : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hF : TLoc id id F Q μ) (hE : TLoc id id E Q μ) (hO : TLoc id id O Q μ) (k' k : ℕ) :
    ‖((1:Matrix J J ℝ)-farP k')*realMat F E O*farP k‖ ≤ 4*(cCut Q μ*Real.exp (-(μ/8)*((k:ℝ)-k'))*nT (μ/8)) := by
  have t2 := nT_nonneg (show 0<μ/2 by positivity)
  have t4 := nT_nonneg (show 0<μ/4 by positivity)
  have hC : 0 ≤ cCut Q μ := by unfold cCut; positivity
  have le3 : Q*Q*nT (μ/2)*Q*nT (μ/4) ≤ cCut Q μ := by
    unfold cCut; have : 0 ≤ Q*Q*nT (μ/2) := by positivity
    linarith
  have le2 : Q*Q*nT (μ/2) ≤ cCut Q μ := by
    unfold cCut; have : 0 ≤ Q*Q*nT (μ/2)*Q*nT (μ/4) := by positivity
    linarith
  have hμ2 : 0<μ/2 := by positivity
  have tri : ∀ {X Y Z : Matrix I I ℝ},TLoc id id X Q μ → TLoc id id Y Q μ → TLoc id id Z Q μ →
      TLoc id id (X*Y*Z) (cCut Q μ) (μ/4) := by
    intro X Y Z hX hY hZ
    have h := tloc_mul' (by positivity) hQ hμ2 (tloc_mul' hQ hQ hμ hX hY) (tloc_mono hZ hQ le_rfl (by linarith))
    rw [show μ/2/2=μ/4 by ring] at h
    exact tloc_mono h hC le3 le_rfl
  have dbl : ∀ {X Y : Matrix I I ℝ},TLoc id id X Q μ → TLoc id id Y Q μ →
      TLoc id id (X*Y) (cCut Q μ) (μ/4) := fun hX hY =>
    tloc_mono (tloc_mul' hQ hQ hμ hX hY) hC le2 (by linarith)
  have tA := tri hF hE hF
  have tB := dbl hF hO
  have tC : TLoc id id (-(O*F)) (cCut Q μ) (μ/4) := by
    have h := tloc_smul (-1) (dbl hO hF)
    rw [abs_neg,abs_one,one_mul,neg_one_smul] at h; exact h
  have tD : TLoc id id ((1/2:ℝ) • (F*F*E+E*(F*F))) (cCut Q μ) (μ/4) := by
    have h := tloc_smul (1/2:ℝ) (tloc_add (tri hF hF hE) (show TLoc id id (E*(F*F)) (cCut Q μ) (μ/4) by rw [← Matrix.mul_assoc]; exact tri hE hF hF))
    refine tloc_mono h hC ?_ le_rfl
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith
  have g := fun (X : Matrix I I ℝ) (h : TLoc id id X (cCut Q μ) (μ/4)) => tloc_cut hC (show 0<μ/4 by positivity) h k' k
  have gA := g _ tA; have gB := g _ tB; have gC := g _ tC; have gD := g _ tD
  rw [show μ/4/2=μ/8 by ring] at gA gB gC gD
  refine (fb_cut _ _ _ _ k' k).trans ?_
  linarith

/-- **The two roots, uniformly**: the free and the bare root are torus-local and differ by a
face-local matrix, with one rate and one constant. -/
theorem roots_floc {ν : ℝ} (hν : 0<ν) :
    ∃ Q μ : ℝ,0 ≤ Q ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M],
      TLoc id id (freeRoot n M hν) Q μ ∧ TLoc id id (bareRoot ν n M) Q μ ∧
        FLoc (freeRoot n M hν-bareRoot ν n M) Q μ := by
  obtain ⟨t1,ht1,L1,hL1,h1⟩ := roots_decay215 hν
  obtain ⟨t2,ht2,L2,hL2,h2⟩ := bare_root_decay hν
  obtain ⟨t3,ht3,L3,hL3,h3⟩ := face_root_exp hν
  set μ := min t1 (min t2 t3)
  have m1 : μ ≤ t1 := min_le_left _ _
  have m2 : μ ≤ t2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : μ ≤ t3 := (min_le_right _ _).trans (min_le_right _ _)
  have hμ : 0<μ := lt_min ht1 (lt_min ht2 ht3)
  refine ⟨L1+L2+L3,μ,by positivity,hμ,fun n M _ => ⟨fun x y => ?_,fun x y => ?_,fun x y => ?_⟩⟩
  · have h := (h1 n M le_rfl (zero_stiff hν) x y).1
    refine h.trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    have := torus_le_slab x y
    have : (0:ℝ) ≤ torusSteps x y := Nat.cast_nonneg _
    simp only [id]; nlinarith
  · refine (h2 n M x y).trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    have : (0:ℝ) ≤ torusSteps x y := Nat.cast_nonneg _
    simp only [id]; nlinarith
  · refine (h3 n M x y).trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    have : (0:ℝ) ≤ faceDist x y := Nat.cast_nonneg _
    nlinarith

end
end SlabHeat3D
