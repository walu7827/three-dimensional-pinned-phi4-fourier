import SlabHeat3D.M4RetFreeze

/-!
# M4, le:dir-return: far columns of the weighted return, open slab against the torus

directional.tex, proof of le:dir-return: "the completed kernel is the one-leg matrix `T_ret` in
which the entrywise cube is replaced by `(a_l^*SU(t')a_p)^3`, with `U(t')^*` kept on the right";
"Below `T_*` change the marked leg to bare periodic propagation ... as in Lemma gr-loc". The far
algebra of `M4RetFar` with a weighted link `X=SE` of norm at most `e` (`line_far_w`, `ker_far_w`),
the unweighted right factor (`retW_far_alg`), and the weight's far comparison and cut
(`weight_far`, `weight_cut`).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix FiniteMin
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "FJ" => farP (n:=n) (M:=M)
local notation "FI" => farM (faceDepth (n:=n) (M:=M))

/-- The far part of the line difference, a link of norm `≤e`. -/
theorem line_far_w {A A' : Matrix I I ℝ} {E E' : Matrix J J ℝ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hE : ‖E‖ ≤ e) (hE' : ‖E'‖ ≤ e) (r2 r1 R : ℕ) {Φ Ψ1 Ψ2 ΛE ΛF : ℝ}
    (hΦ : ‖(E-E')*FJ r1‖ ≤ Φ) (hΨ1 : ‖rowsF (A-A')*FJ r2‖ ≤ Ψ1) (hΨ2 : ‖FI R*rowsF (A-A')‖ ≤ Ψ2)
    (hΛE : ‖((1:Matrix J J ℝ)-FJ r2)*E*FJ r1‖ ≤ ΛE) (hΛF : ‖((1:Matrix J J ℝ)-FJ r1)*(rowsF A)ᵀ*FI R‖ ≤ ΛF) :
    ‖(lineM A E-lineM A' E')*FI R‖ ≤ (Ψ1*e+2*a*ΛE)*a+2*a*e*ΛF+a*(Φ*a+2*e*ΛF)+a*e*Ψ2 := by
  have hF : ‖rowsF A‖ ≤ a := (rowsF_norm A).trans hA
  have hF' : ‖rowsF A'‖ ≤ a := (rowsF_norm A').trans hA'
  have hFt : ‖(rowsF A)ᵀ‖ ≤ a := by rw [opn_tr]; exact hF
  have hd : ‖rowsF (A-A')‖ ≤ 2*a := by
    rw [← rowsF_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have hdE : ‖E-E'‖ ≤ 2*e := (norm_sub_le _ _).trans (by linarith)
  have eq : (lineM A E-lineM A' E')*FI R=rowsF (A-A')*E*(rowsF A)ᵀ*FI R+
      rowsF A'*((E-E')*(rowsF A)ᵀ*FI R)+rowsF A'*E'*(FI R*rowsF (A-A'))ᵀ := by
    rw [transpose_mul,farM_tr]
    simp only [lineM,← rowsF_sub,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  rw [eq]
  have t1 : ‖rowsF (A-A')*E*(rowsF A)ᵀ*FI R‖ ≤ (Ψ1*e+2*a*ΛE)*a+2*a*e*ΛF := by
    refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    have i1 : ‖rowsF (A-A')*E*FJ r1‖ ≤ Ψ1*e+2*a*ΛE := by
      refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r2 r1).trans ?_
      have := mul_le_mul hΨ1 hE (norm_nonneg _) ((norm_nonneg _).trans hΨ1)
      have := mul_le_mul hd hΛE (norm_nonneg _) (by positivity)
      rw [← farP_eq,← farP_eq] at *; linarith
    have i2 : ‖rowsF (A-A')*E‖ ≤ 2*a*e :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hd hE (norm_nonneg _) (by positivity))
    rw [← farP_eq]
    have := mul_le_mul i1 hFt (norm_nonneg _) ((norm_nonneg _).trans i1)
    have := mul_le_mul i2 hΛF (norm_nonneg _) (by positivity)
    linarith
  have t2 : ‖rowsF A'*((E-E')*(rowsF A)ᵀ*FI R)‖ ≤ a*(Φ*a+2*e*ΛF) := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF' ?_ (norm_nonneg _) ha)
    refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    rw [← farP_eq]
    have := mul_le_mul hΦ hFt (norm_nonneg _) ((norm_nonneg _).trans hΦ)
    have := mul_le_mul hdE hΛF (norm_nonneg _) (by positivity)
    linarith
  have t3 : ‖rowsF A'*E'*(FI R*rowsF (A-A'))ᵀ‖ ≤ a*e*Ψ2 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    have : ‖rowsF A'*E'‖ ≤ a*e :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF' hE' (norm_nonneg _) ha)
    exact mul_le_mul this hΨ2 (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

/-- The far part of the kernel difference, links of norm `≤e`. -/
theorem ker_far_w {A A' : Matrix I I ℝ} {E E' : Matrix J J ℝ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hE : ‖E‖ ≤ e) (hE' : ‖E'‖ ≤ e) (R : ℕ) :
    ‖(kerM A E-kerM A' E')*FJ R‖ ≤ 3*(a^2*e)^2*‖(lineM A E-lineM A' E')*FI R‖ := by
  have hL : ‖lineM A E‖ ≤ a^2*e := (line_norm A E).trans (by gcongr)
  have hL' : ‖lineM A' E'‖ ≤ a^2*e := (line_norm A' E').trans (by gcongr)
  rw [ker_sub,Matrix.mul_assoc,momT_far,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (FI R)]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) momT_norm).trans ?_
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]
  refine (mul_le_of_le_one_left (norm_nonneg _) momT_norm).trans ?_
  rw [cube_sub,had_far]
  refine (had_norm205 _ _).trans ?_
  rw [mul_comm (3*(a^2*e)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := had_norm205 (lineM A E) (lineM A E)
  have h2 := had_norm205 (lineM A E) (lineM A' E')
  have h3 := had_norm205 (lineM A' E') (lineM A' E')
  have q : 0 ≤ a^2*e := by positivity
  have p1 : ‖lineM A E‖*‖lineM A E‖ ≤ (a^2*e)*(a^2*e) := mul_le_mul hL hL (norm_nonneg _) q
  have p2 : ‖lineM A E‖*‖lineM A' E'‖ ≤ (a^2*e)*(a^2*e) := mul_le_mul hL hL' (norm_nonneg _) q
  have p3 : ‖lineM A' E'‖*‖lineM A' E'‖ ≤ (a^2*e)*(a^2*e) := mul_le_mul hL' hL' (norm_nonneg _) q
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (lineM A E ⊙ lineM A E) (lineM A E ⊙ lineM A' E')
  nlinarith

/-- **The far part of the weighted return** `K(X)U^T`, the propagation `U` kept on the right. -/
theorem retW_far_alg {A A' : Matrix I I ℝ} {X X' E E' : Matrix J J ℝ} {k : ℝ}
    (hk1 : ‖kerM A X‖ ≤ k) (hk2 : ‖kerM A' X'‖ ≤ k) (hE : ‖E‖ ≤ 1)
    (hEt : Eᵀ=refl*E*refl) (hEt' : E'ᵀ=refl*E'*refl) (r1 R : ℕ) {Kf Λ Φ : ℝ}
    (hK : ‖(kerM A X-kerM A' X')*FJ r1‖ ≤ Kf) (hΛ : ‖((1:Matrix J J ℝ)-FJ r1)*Eᵀ*FJ R‖ ≤ Λ)
    (hΦ : ‖(E-E')*FJ R‖ ≤ Φ) :
    ‖(kerM A X*Eᵀ-kerM A' X'*E'ᵀ)*FJ R‖ ≤ Kf+2*k*Λ+k*Φ := by
  have hk : ‖kerM A X-kerM A' X'‖ ≤ 2*k := (norm_sub_le _ _).trans (by linarith)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk1
  have e : kerM A X*Eᵀ-kerM A' X'*E'ᵀ=(kerM A X-kerM A' X')*Eᵀ+kerM A' X'*(Eᵀ-E'ᵀ) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [e,Matrix.add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    rw [← farP_eq,← farP_eq,opn_tr]
    have := mul_le_mul hK hE (norm_nonneg _) ((norm_nonneg _).trans hK)
    have := mul_le_mul hk hΛ (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg ((kerM A X-kerM A' X')*FJ r1)]
  · have e2 : (Eᵀ-E'ᵀ)*FJ R=refl*((E-E')*FJ R)*refl := by
      have h : (refl*E*refl-refl*E'*refl)*FJ R=refl*(E-E')*(refl*FJ R) := by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      rw [hEt,hEt',h,refl_farP]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc,e2]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hk2 ?_ (norm_nonneg _) hk0)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) refl_norm).trans ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) refl_norm).trans hΦ)

/-- **The weighted link far from the faces**: open weight and propagation against the torus ones. -/
theorem weight_far {S S' E E' : Matrix J J ℝ} {σ : ℝ} (hS : ‖S‖ ≤ σ) (hS' : ‖S'‖ ≤ σ) (hE : ‖E‖ ≤ 1) (r' r : ℕ) :
    ‖(S*E-S'*E')*FJ r‖ ≤ σ*‖(E-E')*FJ r‖+‖(S-S')*FJ r'‖+2*σ*‖((1:Matrix J J ℝ)-FJ r')*E*FJ r‖ := by
  have e : (S*E-S'*E')*FJ r=S'*((E-E')*FJ r)+(S-S')*E*FJ r := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  rw [e,add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right hS' (norm_nonneg _))) ?_)
  refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r' r).trans ?_
  rw [← farP_eq,← farP_eq]
  have h1 : ‖(S-S')*FJ r'‖*‖E‖ ≤ ‖(S-S')*FJ r'‖ := mul_le_of_le_one_right (norm_nonneg _) hE
  have h2 : ‖S-S'‖ ≤ 2*σ := (norm_sub_le _ _).trans (by linarith)
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (((1:Matrix J J ℝ)-FJ r')*E*FJ r))
  linarith

/-- **The cut of a weighted link**: through the weight's cut and the propagation's cut. -/
theorem weight_cut (S E : Matrix J J ℝ) (r2 r' r1 : ℕ) :
    ‖((1:Matrix J J ℝ)-FJ r2)*(S*E)*FJ r1‖ ≤
      ‖((1:Matrix J J ℝ)-FJ r2)*S*FJ r'‖*‖E‖+‖S‖*‖((1:Matrix J J ℝ)-FJ r')*E*FJ r1‖ := by
  rw [← Matrix.mul_assoc]
  refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r' r1).trans ?_
  rw [← farP_eq,← farP_eq]
  gcongr
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [farP_eq]; exact near_norm _ _

end
end SlabHeat3D.EulerSum

namespace SlabHeat3D.EulerSum
open Finset Set Matrix FiniteMin
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **The weighted return far from the faces**, open slab against the torus: for weights `S,S'`
that are bounded, agree far from the faces and are exponentially local, the far columns of
`K(SU(t))U(t)^T-K(S'P(t))P(t)^T` are `Qe^{tK}(1+t)e^{-cR}`. -/
theorem retW_far {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖S‖ ≤ σ → ‖S'‖ ≤ σ → (∀ r : ℕ,‖(S-S')*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ r' r : ℕ,r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {t : ℝ},0 ≤ t → ∀ R : ℕ,
      ‖(kerM (freeRoot n M hν)⁻¹ (S*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ-
        kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ)*farP R‖ ≤
        Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R) := by
  obtain ⟨κ1,μ,hκ1,hμ,hloc⟩ := flow_locality hν
  obtain ⟨t0,ht0,La,hLa,hdec⟩ := roots_decay215 hν
  obtain ⟨s,hs,Lf,hLf,hface⟩ := face_inv_exp hν
  obtain ⟨κ2,τ,Qf,hκ2,hτ,hQf,hfar⟩ := far_op hν
  set c0 := min (min (μ/2) (t0/2)) (min (min (s/2) τ) cs) with hc0
  have hc0p : 0<c0 := lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) hτ) hcs)
  set SE := 2*(2*(1+1/(μ/2)))^3
  set SF := 2*(2*(1+1/(t0/2)))^3
  set SS := 2*(4*(1+1/(s/2))*(2*(1+1/(s/2)))^2)
  have hSE : 0 ≤ SE := by positivity
  have hSF : 0 ≤ SF := by positivity
  have hSS : 0 ≤ SS := by positivity
  set B := Qf+SE+La*SF+Lf*SS+Qs
  set a := 1/ν
  have ha : 0 ≤ a := by positivity
  set k := (a^2*σ)^3
  set P := 3*(a^2*σ)^2*((σ+2*a*(1+σ))*a+2*a*σ+a*((1+3*σ)*a+2*σ)+a*σ)+2*k+k
  have hP : 0 ≤ P := by positivity
  refine ⟨κ1+κ2,c0/32,B*Real.exp c0*P,by positivity,by positivity,by positivity,?_⟩
  intro n M _ S S' hS hS' hSf hSc t ht R
  set G := Real.exp (t*(κ1+κ2))*(1+t)
  set W' := Real.exp c0*Real.exp (-(c0/32)*R)
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (by linarith)
  have hW' : 0 ≤ W' := by positivity
  have xb : ∀ ci,c0 ≤ ci → ∀ x : ℝ,0 ≤ x → (R:ℝ) ≤ 32*x+32 → Real.exp (-ci*x) ≤ W' := by
    intro ci hci x hx hR
    show Real.exp (-ci*x) ≤ Real.exp c0*Real.exp (-(c0/32)*R)
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  have c1 : c0 ≤ μ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c0 ≤ t0/2 := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : c0 ≤ s/2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have c4 : c0 ≤ τ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have c5 : c0 ≤ cs := (min_le_right _ _).trans (min_le_right _ _)
  have hLS : 0 ≤ La*SF := mul_nonneg hLa.le hSF
  have hLS' : 0 ≤ Lf*SS := mul_nonneg hLf.le hSS
  have hB1 : Qf ≤ B := by linarith
  have hB2 : SE ≤ B := by linarith
  have hB3 : La*SF ≤ B := by linarith
  have hB4 : Lf*SS ≤ B := by linarith
  have hB5 : Qs ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  set Y := B*(G*W')
  have hY : 0 ≤ Y := by positivity
  have hBW : B*W' ≤ Y := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW' hG1) hB0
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
      ∀ r' r : ℕ,r' ≤ r → (R:ℝ) ≤ 32*((r:ℝ)-r')+32 → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*X*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro X hX r' r hr hR
    refine (cutJ X (by positivity) hμ hX r' r).trans ?_
    have hx := xb (μ/2) c1 _ (cast_le r' r hr) hR
    have := mul_le_mul ek hx (by positivity) (by linarith)
    calc Real.exp (t*κ1)*Real.exp (-(μ/2)*((r:ℝ)-r'))*SE ≤ G*W'*SE := by gcongr
      _ ≤ G*W'*B := by gcongr
      _ = _ := by ring
  have ΛFb : ∀ r' r : ℕ,r' ≤ r → (R:ℝ) ≤ 32*((r:ℝ)-r')+32 →
      ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*(rowsF U₀⁻¹)ᵀ*farM (faceDepth (n:=n) (M:=M)) r‖ ≤ Y := by
    intro r' r hr hR
    refine (cutF U₀⁻¹ hLa.le ht0 (fun i j => (hdec n M le_rfl (zero_stiff hν) i j).2) r' r).trans ?_
    have hx := xb (t0/2) c2 _ (cast_le r' r hr) hR
    calc La*Real.exp (-(t0/2)*((r:ℝ)-r'))*SF = (La*SF)*Real.exp (-(t0/2)*((r:ℝ)-r')) := by ring
      _ ≤ B*W' := mul_le_mul hB3 hx (by positivity) (by linarith)
      _ ≤ Y := hBW
  have Ψb : ∀ r : ℕ,(R:ℝ) ≤ 32*(r:ℝ)+32 →
      ‖rowsF (U₀⁻¹-(bareRoot ν n M)⁻¹)*farP (n:=n) (M:=M) r‖ ≤ Y ∧ ‖farM (faceDepth (n:=n) (M:=M)) r*rowsF (U₀⁻¹-(bareRoot ν n M)⁻¹)‖ ≤ Y := by
    intro r hR
    have hx := xb (s/2) c3 (r:ℝ) (Nat.cast_nonneg _) hR
    have kk : Lf*Real.exp (-(s/2)*r)*SS ≤ Y := by
      calc Lf*Real.exp (-(s/2)*r)*SS = (Lf*SS)*Real.exp (-(s/2)*r) := by ring
        _ ≤ B*W' := mul_le_mul hB4 hx (by positivity) (by linarith)
        _ ≤ Y := hBW
    exact ⟨(faceR _ hLf.le hs (hface n M) r).trans kk,(faceRow _ hLf.le hs (hface n M) r).trans kk⟩
  have Φb : ∀ r : ℕ,(R:ℝ) ≤ 32*(r:ℝ)+32 → ‖(E-E')*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro r hR
    have hx := xb τ c4 (r:ℝ) (Nat.cast_nonneg _) hR
    refine (hfar n M ht r).trans ?_
    calc Qf*Real.exp (t*κ2)*Real.exp (-τ*r)*t = Qf*(Real.exp (t*κ2)*t)*Real.exp (-τ*r) := by ring
      _ ≤ B*G*W' := by gcongr
      _ = _ := by ring
  have Sfb : ∀ r : ℕ,(R:ℝ) ≤ 32*(r:ℝ)+32 → ‖(S-S')*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro r hR
    refine (hSf r).trans ?_
    have hx := xb cs c5 (r:ℝ) (Nat.cast_nonneg _) hR
    exact (mul_le_mul hB5 hx (by positivity) hB0).trans hBW
  have Scb : ∀ r' r : ℕ,r' ≤ r → (R:ℝ) ≤ 32*((r:ℝ)-r')+32 →
      ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*S*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro r' r hr hR
    refine (hSc r' r hr).trans ?_
    have hx := xb cs c5 _ (cast_le r' r hr) hR
    exact (mul_le_mul hB5 hx (by positivity) hB0).trans hBW
  -- the levels
  set r1 := R/2
  set p1 := r1/2
  set q := r1/4
  set p2 := r1/8
  have l1 : r1 ≤ R := Nat.div_le_self _ _
  have l2 : p1 ≤ r1 := Nat.div_le_self _ _
  have l3 : q ≤ p1 := by omega
  have l4 : p2 ≤ q := by omega
  have cR : ∀ x y : ℕ,y ≤ x → R ≤ 32*(x-y)+32 → (R:ℝ) ≤ 32*((x:ℝ)-y)+32 := by
    intro x y hxy h
    have : ((R:ℕ):ℝ) ≤ ((32*(x-y)+32 : ℕ):ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hxy] at this; linarith
  have cR0 : ∀ x : ℕ,R ≤ 32*x+32 → (R:ℝ) ≤ 32*(x:ℝ)+32 := by
    intro x h
    have : ((R:ℕ):ℝ) ≤ ((32*x+32 : ℕ):ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hA : ‖U₀⁻¹‖ ≤ a := hinv_norm (n:=n) (M:=M) hν le_rfl (zero_stiff hν)
  have hA' : ‖(bareRoot ν n M)⁻¹‖ ≤ a := bare_inv_norm hν
  have hE : ‖E‖ ≤ 1 := oneLeg_norm hsym ht
  have hE' : ‖E'‖ ≤ 1 := perMat_norm hν t
  have hX : ‖S*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hX' : ‖S'*E'‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS' hE' (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hΦ : ‖(S*E-S'*E')*farP (n:=n) (M:=M) p1‖ ≤ (1+3*σ)*Y := by
    refine (weight_far hS hS' hE q p1).trans ?_
    have := Φb p1 (cR0 _ (by omega))
    have := Sfb q (cR0 _ (by omega))
    have := ΛEb E hEb q p1 l3 (cR _ _ l3 (by omega))
    nlinarith
  have hΛE : ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) p2)*(S*E)*farP (n:=n) (M:=M) p1‖ ≤ (1+σ)*Y := by
    refine (weight_cut S E p2 q p1).trans ?_
    have h1 := Scb p2 q l4 (cR _ _ l4 (by omega))
    have h2 := ΛEb E hEb q p1 l3 (cR _ _ l3 (by omega))
    have := mul_le_mul h1 hE (norm_nonneg _) hY
    have := mul_le_mul hS h2 (norm_nonneg _) hσ
    nlinarith
  have hline := line_far_w ha hσ hA hA' hX hX' p2 p1 r1 hΦ
    (Ψb p2 (cR0 _ (by omega))).1 (Ψb r1 (cR0 _ (by omega))).2 hΛE (ΛFb p1 r1 l2 (cR _ _ l2 (by omega)))
  have hker := (ker_far_w ha hσ hA hA' hX hX' r1).trans (mul_le_mul_of_nonneg_left hline (by positivity))
  have hk1 : ‖kerM U₀⁻¹ (S*E)‖ ≤ k := (ker_norm _ _).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hX (norm_nonneg _) (by positivity)) 3)
  have hk2 : ‖kerM (bareRoot ν n M)⁻¹ (S'*E')‖ ≤ k := (ker_norm _ _).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' 2) hX' (norm_nonneg _) (by positivity)) 3)
  have hret := retW_far_alg hk1 hk2 hE (oneLeg_transpose hsym t) (per_transpose hν t) r1 R hker
    (ΛEb Eᵀ hEtb r1 R l1 (cR _ _ l1 (by omega))) (Φb R (cR0 _ (by omega)))
  refine hret.trans (le_of_eq ?_)
  simp only [Y,W',G,P]
  ring

end
end SlabHeat3D.EulerSum
