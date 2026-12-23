import SlabHeat3D.M4RetFace

/-!
# M4, le:gr-loc: far columns of the return, open slab against the torus

growing.tex le:gr-loc: "The cut bonds are treated as in Lemma gr-shift: far columns by the
exponential estimate". This file: the bookkeeping tools (exponential sums in the face distance,
Lipschitz depths, `P(t)^*=RP(t)R`, and the cut algebra `far_mul`, `had_far`).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix FiniteMin
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- **Inserting a cut** between two factors. -/
theorem far_mul (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) (dB : β → ℕ) (dC : γ → ℕ) (R' R : ℕ) :
    ‖X*Y*farM dC R‖ ≤ ‖X*farM dB R'‖*‖Y‖+‖X‖*‖((1:Matrix β β ℝ)-farM dB R')*Y*farM dC R‖ := by
  have e : X*Y*farM dC R=X*farM dB R'*(Y*farM dC R)+X*(((1:Matrix β β ℝ)-farM dB R')*Y*farM dC R) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans ?_) (Matrix.l2_opNorm_mul _ _))
  refine mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _) (farM_norm dC R)

theorem had_far (X Y : Matrix α β ℝ) (d : β → ℕ) (R : ℕ) : (X ⊙ Y)*farM d R=(X*farM d R) ⊙ Y := by
  ext a b; simp [farM,hadamard_apply,mul_diagonal]

theorem farM_comm_diag (d : α → ℕ) (R : ℕ) (g : α → ℝ) : farM d R*diagonal g=diagonal g*farM d R := by
  simp [farM,diagonal_mul_diagonal,mul_comm]

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-! ### Sums and depths -/

theorem trd_symm (x y : I) : trd x y=trd y x := by
  have e : ∀ b a : ZMod M,(b-a).valMinAbs.natAbs=(a-b).valMinAbs.natAbs := fun b a => by
    rw [←neg_sub a b,ZMod.natAbs_valMinAbs_neg]
  unfold trd; rw [e y.2.1,e y.2.2]

theorem face_sum' {s : ℝ} (hs : 0<s) (y : I) :
    ∑ x : I,Real.exp (-s*faceDist x y) ≤ 4*(1+1/s)*(2*(1+1/s))^2 := by
  simpa only [faceDist_symm _ y] using face_sum hs y

theorem depth_slab (x y : I) : (faceDepth y:ℝ) ≤ faceDepth x+slabDistance x y := by
  unfold faceDepth slabDistance slabSteps
  have h : min y.1.val (n-y.1.val) ≤ min x.1.val (n-x.1.val)+((y.1.val:ℤ)-x.1.val).natAbs := by
    have := x.1.isLt; have := y.1.isLt; omega
  have h2 : min y.1.val (n-y.1.val) ≤ min x.1.val (n-x.1.val)+(((y.1.val:ℤ)-x.1.val).natAbs+
      (y.2.1-x.2.1).valMinAbs.natAbs+(y.2.2-x.2.2).valMinAbs.natAbs) := by omega
  exact_mod_cast h2

theorem depth_torus (x y : I) : (faceDepth y:ℝ) ≤ faceDepth x+torusSteps x y := by
  have h := vm_depth_lip x.1 y.1
  rw [torusSteps_eq]
  unfold faceDepth
  have h2 : min y.1.val (n-y.1.val) ≤ min x.1.val (n-x.1.val)+((zN (y.1-x.1)).valMinAbs.natAbs+trd x y) := by
    omega
  have h3 : ((min y.1.val (n-y.1.val) : ℕ):ℝ) ≤ ((min x.1.val (n-x.1.val)+((zN (y.1-x.1)).valMinAbs.natAbs+trd x y) : ℕ):ℝ) := by
    exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

theorem jdepth_coord (a b : J) : (faceDepth (jSite b):ℝ)-faceDepth (jSite a) ≤ coordDist a b := by
  have := depth_slab (jSite a) (jSite b)
  have e : coordDist a b=slabDistance (jSite a) (jSite b) := rfl
  linarith

theorem jdepth_torus (a b : J) : (faceDepth (jSite b):ℝ)-faceDepth (jSite a) ≤ torusDist a b := by
  have := depth_torus (jSite a) (jSite b)
  have e : torusDist a b=torusSteps (jSite a) (jSite b) := rfl
  linarith

/-! ### `P(t)^*=RP(t)R` -/

theorem refl_free (X : Matrix I I ℝ) : refl*freeDrift X*refl=-freeDrift X := by
  rw [refl,freeDrift,← fromBlocks_diagonal]
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,fromBlocks_neg,neg_zero]
  congr 1 <;> ext i j <;> simp [mul_diagonal,diagonal_mul,diagonal_apply]

theorem per_transpose {ν : ℝ} (hν : 0<ν) (t : ℝ) : (perMat ν n M t)ᵀ=refl*perMat ν n M t*refl := by
  set C := perGen ν n M
  have hC : refl*C*refl=Cᵀ := by
    rw [perGen_tr hν]
    show refl*(freeDrift (bareRoot ν n M))ᵀ*refl=-(freeDrift (bareRoot ν n M))ᵀ
    have h := congrArg Matrix.transpose (refl_free (n:=n) (M:=M) (bareRoot ν n M))
    have hr : (refl (n:=n) (M:=M))ᵀ=refl := by simp [refl,diagonal_transpose]
    rwa [transpose_mul,transpose_mul,hr,transpose_neg,← Matrix.mul_assoc] at h
  ext b c
  rw [transpose_apply]
  change mflow C t (Pi.single b 1) c=_
  rw [← mflow_entry_tr,← hC,← mflow_conj C refl refl_sq t]
  simp only [refl,mul_diagonal,diagonal_mul,mulVec_diagonal]
  have e : diagonal (Sum.elim (fun _ : I => (1:ℝ)) (fun _ => -1)) *ᵥ (Pi.single c (1:ℝ) : J → ℝ)=
      Sum.elim (fun _ : I => (1:ℝ)) (fun _ => -1) c • (Pi.single c (1:ℝ) : J → ℝ) := by
    ext x; rw [mulVec_diagonal]; by_cases h : x=c
    · subst h; simp
    · simp [h]
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul]
  change _=Sum.elim (fun _ : I => (1:ℝ)) (fun _ => -1) b*mflow C t (Pi.single c 1) b*_
  ring

theorem refl_farP (R : ℕ) : refl*farP (n:=n) (M:=M) R=farP R*refl := by
  rw [refl,farP_eq,farM_comm_diag]

theorem refl_opn : ‖(refl : Matrix J J ℝ)‖ ≤ 1 := refl_norm

/-! ### The far algebra of `L`, the cube and the return -/

local notation "FJ" => farP (n:=n) (M:=M)
local notation "FI" => farM (faceDepth (n:=n) (M:=M))

theorem momT_far (R : ℕ) : (momT : Matrix I J ℝ)*FJ R=FI R*momT := by
  ext i c; rcases c with c|c <;> by_cases h : c=i <;>
    simp [momT,farP_eq,farM,mul_diagonal,diagonal_mul,jSite,h]

/-- The far part of the line difference, factor by factor. -/
theorem line_far {A A' : Matrix I I ℝ} {E E' : Matrix J J ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a)
    (hE : ‖E‖ ≤ 1) (hE' : ‖E'‖ ≤ 1) (r2 r1 R : ℕ) {Φ Ψ1 Ψ2 ΛE ΛF : ℝ}
    (hΦ : ‖(E-E')*FJ r1‖ ≤ Φ) (hΨ1 : ‖rowsF (A-A')*FJ r2‖ ≤ Ψ1) (hΨ2 : ‖FI R*rowsF (A-A')‖ ≤ Ψ2)
    (hΛE : ‖((1:Matrix J J ℝ)-FJ r2)*E*FJ r1‖ ≤ ΛE) (hΛF : ‖((1:Matrix J J ℝ)-FJ r1)*(rowsF A)ᵀ*FI R‖ ≤ ΛF) :
    ‖(lineM A E-lineM A' E')*FI R‖ ≤ (Ψ1+2*a*ΛE)*a+2*a*ΛF+a*(Φ*a+2*ΛF)+a*Ψ2 := by
  have hF : ‖rowsF A‖ ≤ a := (rowsF_norm A).trans hA
  have hF' : ‖rowsF A'‖ ≤ a := (rowsF_norm A').trans hA'
  have hFt : ‖(rowsF A)ᵀ‖ ≤ a := by rw [opn_tr]; exact hF
  have hd : ‖rowsF (A-A')‖ ≤ 2*a := by
    rw [← rowsF_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have hdE : ‖E-E'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have e : (lineM A E-lineM A' E')*FI R=rowsF (A-A')*E*(rowsF A)ᵀ*FI R+
      rowsF A'*((E-E')*(rowsF A)ᵀ*FI R)+rowsF A'*E'*(FI R*rowsF (A-A'))ᵀ := by
    rw [transpose_mul,farM_tr]
    simp only [lineM,← rowsF_sub,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  rw [e]
  have t1 : ‖rowsF (A-A')*E*(rowsF A)ᵀ*FI R‖ ≤ (Ψ1+2*a*ΛE)*a+2*a*ΛF := by
    refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    have i1 : ‖rowsF (A-A')*E*FJ r1‖ ≤ Ψ1+2*a*ΛE := by
      refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r2 r1).trans ?_
      have := mul_le_mul hΨ1 hE (norm_nonneg _) ((norm_nonneg _).trans hΨ1)
      have := mul_le_mul hd hΛE (norm_nonneg _) (by positivity)
      rw [← farP_eq,← farP_eq] at *; linarith
    have i2 : ‖rowsF (A-A')*E‖ ≤ 2*a :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hd hE (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    rw [← farP_eq]
    have := mul_le_mul i1 hFt (norm_nonneg _) ((norm_nonneg _).trans i1)
    have := mul_le_mul i2 hΛF (norm_nonneg _) (by positivity)
    linarith
  have t2 : ‖rowsF A'*((E-E')*(rowsF A)ᵀ*FI R)‖ ≤ a*(Φ*a+2*ΛF) := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF' ?_ (norm_nonneg _) ha)
    refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    rw [← farP_eq]
    have := mul_le_mul hΦ hFt (norm_nonneg _) ((norm_nonneg _).trans hΦ)
    have := mul_le_mul hdE hΛF (norm_nonneg _) (by norm_num)
    linarith
  have t3 : ‖rowsF A'*E'*(FI R*rowsF (A-A'))ᵀ‖ ≤ a*Ψ2 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    have : ‖rowsF A'*E'‖ ≤ a :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hF' hE' (norm_nonneg _) ha).trans_eq (mul_one _))
    exact mul_le_mul this hΨ2 (norm_nonneg _) ha
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

/-- The far part of the kernel difference. -/
theorem ker_far {A A' : Matrix I I ℝ} {E E' : Matrix J J ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a)
    (hE : ‖E‖ ≤ 1) (hE' : ‖E'‖ ≤ 1) (R : ℕ) :
    ‖(kerM A E-kerM A' E')*FJ R‖ ≤ 3*a^4*‖(lineM A E-lineM A' E')*FI R‖ := by
  have hL : ‖lineM A E‖ ≤ a^2 := (line_norm A E).trans (by
    calc ‖A‖^2*‖E‖ ≤ a^2*1 := by gcongr
      _ = _ := mul_one _)
  have hL' : ‖lineM A' E'‖ ≤ a^2 := (line_norm A' E').trans (by
    calc ‖A'‖^2*‖E'‖ ≤ a^2*1 := by gcongr
      _ = _ := mul_one _)
  rw [ker_sub,Matrix.mul_assoc,momT_far,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (FI R)]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) momT_norm).trans ?_
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]
  refine (mul_le_of_le_one_left (norm_nonneg _) momT_norm).trans ?_
  rw [cube_sub,had_far]
  refine (had_norm205 _ _).trans ?_
  rw [mul_comm (3*a^4)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := had_norm205 (lineM A E) (lineM A E)
  have h2 := had_norm205 (lineM A E) (lineM A' E')
  have h3 := had_norm205 (lineM A' E') (lineM A' E')
  have p1 : ‖lineM A E‖*‖lineM A E‖ ≤ a^2*a^2 := mul_le_mul hL hL (norm_nonneg _) (by positivity)
  have p2 : ‖lineM A E‖*‖lineM A' E'‖ ≤ a^2*a^2 := mul_le_mul hL hL' (norm_nonneg _) (by positivity)
  have p3 : ‖lineM A' E'‖*‖lineM A' E'‖ ≤ a^2*a^2 := mul_le_mul hL' hL' (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (lineM A E ⊙ lineM A E) (lineM A E ⊙ lineM A' E')
  nlinarith

/-- The far part of the return difference. -/
theorem ret_far_alg {A A' : Matrix I I ℝ} {E E' : Matrix J J ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a)
    (hE : ‖E‖ ≤ 1) (hE' : ‖E'‖ ≤ 1) (hEt : Eᵀ=refl*E*refl) (hEt' : E'ᵀ=refl*E'*refl) (r1 R : ℕ) {Kf Λ Φ : ℝ}
    (hK : ‖(kerM A E-kerM A' E')*FJ r1‖ ≤ Kf) (hΛ : ‖((1:Matrix J J ℝ)-FJ r1)*Eᵀ*FJ R‖ ≤ Λ)
    (hΦ : ‖(E-E')*FJ R‖ ≤ Φ) :
    ‖(retM A E-retM A' E')*FJ R‖ ≤ Kf+2*a^6*Λ+a^6*Φ := by
  have hk : ‖kerM A E-kerM A' E'‖ ≤ 2*a^6 := by
    have k1 := ker_norm A E; have k2 := ker_norm A' E'
    have b1 : (‖A‖^2*‖E‖)^3 ≤ a^6 := by
      calc (‖A‖^2*‖E‖)^3 ≤ (a^2*1)^3 := by gcongr
        _ = a^6 := by ring
    have b2 : (‖A'‖^2*‖E'‖)^3 ≤ a^6 := by
      calc (‖A'‖^2*‖E'‖)^3 ≤ (a^2*1)^3 := by gcongr
        _ = a^6 := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hK' : ‖kerM A' E'‖ ≤ a^6 := (ker_norm A' E').trans (by
    calc (‖A'‖^2*‖E'‖)^3 ≤ (a^2*1)^3 := by gcongr
      _ = a^6 := by ring)
  rw [ret_sub,Matrix.add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    rw [← farP_eq,← farP_eq,opn_tr]
    have := mul_le_mul hK hE (norm_nonneg _) ((norm_nonneg _).trans hK)
    have := mul_le_mul hk hΛ (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg ((kerM A E-kerM A' E')*FJ r1)]
  · have e : (Eᵀ-E'ᵀ)*FJ R=refl*((E-E')*FJ R)*refl := by
      have h : (refl*E*refl-refl*E'*refl)*FJ R=refl*(E-E')*(refl*FJ R) := by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      rw [hEt,hEt',h,refl_farP]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc,e]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hK' ?_ (norm_nonneg _) (by positivity))
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) refl_norm).trans ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) refl_norm).trans hΦ)

/-! ### The concrete cuts -/

theorem coordDist_symm' (a b : J) : coordDist a b=coordDist b a := by
  unfold coordDist slabDistance; rw [slab_steps_symm]

theorem slabDist_symm' (x y : I) : slabDistance x y=slabDistance y x := by
  unfold slabDistance; rw [slab_steps_symm]

/-- A slab-local one-leg matrix moves far columns only to far rows. -/
theorem cutJ (X : Matrix J J ℝ) {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ) (hX : ∀ b c,|X b c| ≤ Q*Real.exp (-μ*coordDist b c))
    (R' R : ℕ) : ‖((1:Matrix J J ℝ)-FJ R')*X*FJ R‖ ≤ Q*Real.exp (-(μ/2)*((R:ℝ)-R'))*(2*(2*(1+1/(μ/2)))^3) := by
  rw [farP_eq,farP_eq]
  exact local_cut X _ _ coordDist hQ hμ.le (by positivity) hX jdepth_coord
    (fun a => coord_exponential_sum a (by positivity))
    (fun b => by simpa only [coordDist_symm' _ b] using coord_exponential_sum b (show 0<μ/2 by positivity)) R' R

theorem cutF (A : Matrix I I ℝ) {L t : ℝ} (hL : 0 ≤ L) (ht : 0<t) (hA : ∀ i j,|A i j| ≤ L*Real.exp (-t*slabDistance i j))
    (R' R : ℕ) : ‖((1:Matrix J J ℝ)-FJ R')*(rowsF A)ᵀ*FI R‖ ≤ L*Real.exp (-(t/2)*((R:ℝ)-R'))*(2*(2*(1+1/(t/2)))^3) := by
  have hS : (2*(1+1/(t/2)))^3 ≤ 2*(2*(1+1/(t/2)))^3 := by
    have : 0 ≤ (2*(1+1/(t/2)))^3 := by positivity
    linarith
  rw [farP_eq]
  refine local_cut _ _ _ (fun c i => slabDistance (jSite c) i) hL ht.le (by positivity) (fun c i => ?_)
    (fun c i => ?_) (fun c => ?_) (fun i => ?_) R' R
  · rcases c with c|c
    · simp only [transpose_apply,rowsF,energyPositionRow,Sum.elim_inl,jSite,id]
      rw [slabDist_symm']; exact hA i c
    · simp only [transpose_apply,rowsF,energyPositionRow,Sum.elim_inr,abs_zero]; positivity
  · have := depth_slab (jSite c) i; linarith
  · exact (slab_exponential_sum (jSite c) (by positivity)).trans hS
  · rw [Fintype.sum_sum_type]
    have h := slab_exponential_sum i (show 0<t/2 by positivity)
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id,slabDist_symm' _ i]
    linarith

theorem faceR (X : Matrix I I ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : 0<s) (hX : ∀ i j,|X i j| ≤ L*Real.exp (-s*faceDist i j))
    (R : ℕ) : ‖rowsF X*FJ R‖ ≤ L*Real.exp (-(s/2)*R)*(2*(4*(1+1/(s/2))*(2*(1+1/(s/2)))^2)) := by
  have h0 : 0 ≤ 4*(1+1/(s/2))*(2*(1+1/(s/2)))^2 := by positivity
  rw [farP_eq]
  refine face_cut _ _ (fun i c => (faceDist i (jSite c):ℝ)) hL hs.le (by positivity) (fun i c => ?_)
    (fun i c => ?_) (fun i => ?_) (fun c => ?_) R
  · rcases c with c|c
    · simp only [rowsF,energyPositionRow,Sum.elim_inl,jSite,id]; exact hX i c
    · simp only [rowsF,energyPositionRow,Sum.elim_inr,abs_zero]; positivity
  · unfold faceDist; push_cast; have := (Nat.cast_nonneg (α:=ℝ) (faceDepth i)); have := (Nat.cast_nonneg (α:=ℝ) (trd i (jSite c))); linarith
  · rw [Fintype.sum_sum_type]
    have h := face_sum (show 0<s/2 by positivity) i
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
    linarith
  · have := face_sum' (show 0<s/2 by positivity) (jSite c); linarith

theorem faceRow (X : Matrix I I ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : 0<s) (hX : ∀ i j,|X i j| ≤ L*Real.exp (-s*faceDist i j))
    (R : ℕ) : ‖FI R*rowsF X‖ ≤ L*Real.exp (-(s/2)*R)*(2*(4*(1+1/(s/2))*(2*(1+1/(s/2)))^2)) := by
  have h0 : 0 ≤ 4*(1+1/(s/2))*(2*(1+1/(s/2)))^2 := by positivity
  refine face_cut_row _ _ (fun i c => (faceDist i (jSite c):ℝ)) hL hs.le (by positivity) (fun i c => ?_)
    (fun i c => ?_) (fun i => ?_) (fun c => ?_) R
  · rcases c with c|c
    · simp only [rowsF,energyPositionRow,Sum.elim_inl,jSite,id]; exact hX i c
    · simp only [rowsF,energyPositionRow,Sum.elim_inr,abs_zero]; positivity
  · unfold faceDist; push_cast; have := (Nat.cast_nonneg (α:=ℝ) (faceDepth (jSite c))); have := (Nat.cast_nonneg (α:=ℝ) (trd i (jSite c))); linarith
  · rw [Fintype.sum_sum_type]
    have h := face_sum (show 0<s/2 by positivity) i
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
    linarith
  · have := face_sum' (show 0<s/2 by positivity) (jSite c); linarith

/-- `far_flow` in operator norm. -/
theorem far_op {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ Q : ℝ,0 ≤ κ ∧ 0<τ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {t : ℝ},0 ≤ t → ∀ R : ℕ,
      ‖(oneLegMat (freeRoot n M hν) t-perMat ν n M t)*farP R‖ ≤ Q*Real.exp (t*κ)*Real.exp (-τ*R)*t := by
  obtain ⟨κ,τ,Q,hκ,hτ,hQ,h⟩ := far_flow hν
  refine ⟨κ,τ,Q,hκ,hτ,hQ,fun n M _ t ht R => opn_of_en _ (by positivity) fun v => ?_⟩
  rw [← mulVec_mulVec,sub_mulVec,← oneLeg_mulVec,← per_mulVec]
  exact (h n M ht R v).trans_eq (by ring)

/-- **le:gr-loc, far columns of the return**: open slab (free ends) against the torus,
`‖(K_0(t)U_0(t)^*-K_{per}(t)P(t)^*)E_{>R}‖≤Qe^{Kt}(1+t)e^{-cR}`. -/
theorem ret_far {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {t : ℝ},0 ≤ t → ∀ R : ℕ,
      ‖(retM (freeRoot n M hν)⁻¹ (oneLegMat (freeRoot n M hν) t)-retM (bareRoot ν n M)⁻¹ (perMat ν n M t))*farP R‖ ≤
        Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R) := by
  obtain ⟨κ1,μ,hκ1,hμ,hloc⟩ := flow_locality hν
  obtain ⟨t0,ht0,La,hLa,hdec⟩ := roots_decay215 hν
  obtain ⟨s,hs,Lf,hLf,hface⟩ := face_inv_exp hν
  obtain ⟨κ2,τ,Qf,hκ2,hτ,hQf,hfar⟩ := far_op hν
  set c0 := min (min (μ/2) (t0/2)) (min (s/2) τ) with hc0
  have hc0p : 0<c0 := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hτ)
  set SE := 2*(2*(1+1/(μ/2)))^3
  set SF := 2*(2*(1+1/(t0/2)))^3
  set SS := 2*(4*(1+1/(s/2))*(2*(1+1/(s/2)))^2)
  have hSE : 0 ≤ SE := by positivity
  have hSF : 0 ≤ SF := by positivity
  have hSS : 0 ≤ SS := by positivity
  set B := Qf+SE+La*SF+Lf*SS
  set a := 1/ν
  have ha : 0 ≤ a := by positivity
  set P := 3*a^4*((1+2*a)*a+2*a+a*(a+2)+a)+3*a^6
  have hP : 0 ≤ P := by positivity
  refine ⟨κ1+κ2,c0/8,B*Real.exp c0*P,by positivity,by positivity,by positivity,?_⟩
  intro n M _ t ht R
  set G := Real.exp (t*(κ1+κ2))*(1+t)
  set W' := Real.exp c0*Real.exp (-(c0/8)*R)
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (by linarith)
  have hW' : 0 ≤ W' := by positivity
  have xb : ∀ ci,c0 ≤ ci → ∀ x : ℝ,0 ≤ x → (R:ℝ) ≤ 8*x+8 → Real.exp (-ci*x) ≤ W' := by
    intro ci hci x hx hR
    show Real.exp (-ci*x) ≤ Real.exp c0*Real.exp (-(c0/8)*R)
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  have c1 : c0 ≤ μ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c0 ≤ t0/2 := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : c0 ≤ s/2 := (min_le_right _ _).trans (min_le_left _ _)
  have c4 : c0 ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  have hLS : 0 ≤ La*SF := mul_nonneg hLa.le hSF
  have hLS' : 0 ≤ Lf*SS := mul_nonneg hLf.le hSS
  have hB1 : Qf ≤ B := by linarith
  have hB2 : SE ≤ B := by linarith
  have hB3 : La*SF ≤ B := by linarith
  have hB4 : Lf*SS ≤ B := by linarith
  have hBGW : 0 ≤ B*(G*W') := by have : 0 ≤ B := by linarith
                                 positivity
  set U₀ := freeRoot n M hν
  set E := oneLegMat U₀ t
  set E' := perMat ν n M t
  have hsym : U₀ᵀ=U₀ := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hEb : ∀ b c,|E b c| ≤ Real.exp (t*κ1)*Real.exp (-μ*coordDist b c) := fun b c => by
    rw [neg_mul]; exact hloc n M le_rfl (zero_stiff hν) ht b c
  have hEtb : ∀ b c,|Eᵀ b c| ≤ Real.exp (t*κ1)*Real.exp (-μ*coordDist b c) := fun b c => by
    rw [transpose_apply,coordDist_symm']; exact hEb c b
  have ek : Real.exp (t*κ1) ≤ G := by
    refine le_trans (Real.exp_le_exp.mpr (by nlinarith)) (le_mul_of_one_le_right (by positivity) (by linarith))
  have ek2 : Real.exp (t*κ2)*t ≤ G := by
    refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (by linarith) ht (by positivity)
  have cast_le : ∀ r' r : ℕ,r' ≤ r → (0:ℝ) ≤ (r:ℝ)-r' := fun r' r h => by
    have : (r':ℝ) ≤ r := by exact_mod_cast h
    linarith
  have ΛEb : ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,(∀ b c,|X b c| ≤ Real.exp (t*κ1)*Real.exp (-μ*coordDist b c)) →
      ∀ r' r : ℕ,r' ≤ r → (R:ℝ) ≤ 8*((r:ℝ)-r')+8 → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*X*farP (n:=n) (M:=M) r‖ ≤ B*(G*W') := by
    intro X hX r' r hr hR
    refine (cutJ X (by positivity) hμ hX r' r).trans ?_
    have hx := xb (μ/2) c1 _ (cast_le r' r hr) hR
    have := mul_le_mul ek hx (by positivity) (by linarith)
    calc Real.exp (t*κ1)*Real.exp (-(μ/2)*((r:ℝ)-r'))*SE ≤ G*W'*SE := by gcongr
      _ ≤ G*W'*B := by gcongr
      _ = _ := by ring
  have ΛFb : ∀ r' r : ℕ,r' ≤ r → (R:ℝ) ≤ 8*((r:ℝ)-r')+8 →
      ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*(rowsF U₀⁻¹)ᵀ*farM (faceDepth (n:=n) (M:=M)) r‖ ≤ B*(G*W') := by
    intro r' r hr hR
    refine (cutF U₀⁻¹ hLa.le ht0 (fun i j => (hdec n M le_rfl (zero_stiff hν) i j).2) r' r).trans ?_
    have hx := xb (t0/2) c2 _ (cast_le r' r hr) hR
    calc La*Real.exp (-(t0/2)*((r:ℝ)-r'))*SF = (La*SF)*Real.exp (-(t0/2)*((r:ℝ)-r')) := by ring
      _ ≤ B*W' := mul_le_mul hB3 hx (by positivity) (by linarith)
      _ ≤ B*(G*W') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW' hG1) (by linarith)
  have Ψb : ∀ r : ℕ,(R:ℝ) ≤ 8*(r:ℝ)+8 →
      ‖rowsF (U₀⁻¹-(bareRoot ν n M)⁻¹)*farP (n:=n) (M:=M) r‖ ≤ B*(G*W') ∧ ‖farM (faceDepth (n:=n) (M:=M)) r*rowsF (U₀⁻¹-(bareRoot ν n M)⁻¹)‖ ≤ B*(G*W') := by
    intro r hR
    have hx := xb (s/2) c3 (r:ℝ) (Nat.cast_nonneg _) hR
    have k : Lf*Real.exp (-(s/2)*r)*SS ≤ B*(G*W') := by
      calc Lf*Real.exp (-(s/2)*r)*SS = (Lf*SS)*Real.exp (-(s/2)*r) := by ring
        _ ≤ B*W' := mul_le_mul hB4 hx (by positivity) (by linarith)
        _ ≤ B*(G*W') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW' hG1) (by linarith)
    exact ⟨(faceR _ hLf.le hs (hface n M) r).trans k,(faceRow _ hLf.le hs (hface n M) r).trans k⟩
  have Φb : ∀ r : ℕ,(R:ℝ) ≤ 8*(r:ℝ)+8 → ‖(E-E')*farP (n:=n) (M:=M) r‖ ≤ B*(G*W') := by
    intro r hR
    have hx := xb τ c4 (r:ℝ) (Nat.cast_nonneg _) hR
    refine (hfar n M ht r).trans ?_
    calc Qf*Real.exp (t*κ2)*Real.exp (-τ*r)*t = Qf*(Real.exp (t*κ2)*t)*Real.exp (-τ*r) := by ring
      _ ≤ B*G*W' := by gcongr
      _ = _ := by ring
  -- the levels
  set r1 := R/2
  set p1 := r1/2
  set p2 := r1/4
  have l1 : r1 ≤ R := Nat.div_le_self _ _
  have l2 : p1 ≤ r1 := Nat.div_le_self _ _
  have l3 : p2 ≤ p1 := by omega
  have cR : ∀ x y : ℕ,y ≤ x → R ≤ 8*(x-y)+8 → (R:ℝ) ≤ 8*((x:ℝ)-y)+8 := by
    intro x y hxy h
    have : ((R:ℕ):ℝ) ≤ ((8*(x-y)+8 : ℕ):ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hxy] at this; linarith
  have cR0 : ∀ x : ℕ,R ≤ 8*x+8 → (R:ℝ) ≤ 8*(x:ℝ)+8 := by
    intro x h
    have : ((R:ℕ):ℝ) ≤ ((8*x+8 : ℕ):ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hA : ‖U₀⁻¹‖ ≤ a := hinv_norm (n:=n) (M:=M) hν le_rfl (zero_stiff hν)
  have hA' : ‖(bareRoot ν n M)⁻¹‖ ≤ a := bare_inv_norm hν
  have hE : ‖E‖ ≤ 1 := oneLeg_norm hsym ht
  have hE' : ‖E'‖ ≤ 1 := perMat_norm hν t
  have hline := line_far ha hA hA' hE hE' p2 p1 r1 (Φb p1 (cR0 _ (by omega)))
    (Ψb p2 (cR0 _ (by omega))).1 (Ψb r1 (cR0 _ (by omega))).2 (ΛEb E hEb p2 p1 l3 (cR _ _ l3 (by omega)))
    (ΛFb p1 r1 l2 (cR _ _ l2 (by omega)))
  have hker := (ker_far ha hA hA' hE hE' r1).trans (mul_le_mul_of_nonneg_left hline (by positivity))
  have hret := ret_far_alg ha hA hA' hE hE' (oneLeg_transpose hsym t) (per_transpose hν t) r1 R hker
    (ΛEb Eᵀ hEtb r1 R l1 (cR _ _ l1 (by omega))) (Φb R (cR0 _ (by omega)))
  refine hret.trans (le_of_eq ?_)
  simp only [W',G,P]
  rw [show -(c0/8)*(R:ℝ)=-(c0/8)*R from rfl]
  ring

end

end SlabHeat3D.EulerSum
