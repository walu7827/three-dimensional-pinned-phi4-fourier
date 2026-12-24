import SlabHeat3D.M4RetLegW

/-!
# M4, le:dir-return: far columns of the three-link weighted return

After freezing the position factors (`kerM_freeze`) the three links carry different weights
`P_{r_l}`; "All three position kernels change, so a linear variation does not suffice". The far
algebra of the entrywise product of three different links (`had3_far`, `ker3_far_w`) and the
weighted three-link return far from the faces, open slab against the torus (`retW3_far`).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix FiniteMin
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem had3_far (X Y Z : Matrix α β ℝ) (d : β → ℕ) (R : ℕ) :
    (X ⊙ Y ⊙ Z)*farM d R=(X*farM d R) ⊙ Y ⊙ Z ∧ (X ⊙ Y ⊙ Z)*farM d R=X ⊙ (Y*farM d R) ⊙ Z ∧
      (X ⊙ Y ⊙ Z)*farM d R=X ⊙ Y ⊙ (Z*farM d R) := by
  refine ⟨?_,?_,?_⟩ <;> ext a b <;> simp only [farM_mul,hadamard_apply] <;> split_ifs <;> simp

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "FJ" => farP (n:=n) (M:=M)
local notation "FI" => farM (faceDepth (n:=n) (M:=M))

theorem had3_norm (X Y Z : Matrix I I ℝ) : ‖X ⊙ Y ⊙ Z‖ ≤ ‖X‖*‖Y‖*‖Z‖ :=
  (had_norm205 _ _).trans (mul_le_mul_of_nonneg_right (had_norm205 _ _) (norm_nonneg _))

theorem cube3_sub (L L' : Fin 3 → Matrix I I ℝ) :
    cube3 L-cube3 L'=(L 0-L' 0) ⊙ L 1 ⊙ L 2+L' 0 ⊙ (L 1-L' 1) ⊙ L 2+L' 0 ⊙ L' 1 ⊙ (L 2-L' 2) := by
  ext a b; simp only [cube3,hadamard_apply,sub_apply,add_apply]; ring

theorem kerM3_norm (A : Matrix I I ℝ) (E : Fin 3 → Matrix J J ℝ) {a e : ℝ} (hA : ‖A‖ ≤ a) (he : 0 ≤ e)
    (hE : ∀ l,‖E l‖ ≤ e) : ‖kerM3 A E‖ ≤ (a^2*e)^3 := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hL : ∀ l,‖lineM A (E l)‖ ≤ a^2*e := fun l => (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) (hE l) (norm_nonneg _) (by positivity))
  refine (sandwich_norm _).trans ((had3_norm _ _ _).trans ?_)
  have q : 0 ≤ a^2*e := by positivity
  calc _ ≤ (a^2*e)*(a^2*e)*(a^2*e) := mul_le_mul (mul_le_mul (hL 0) (hL 1) (norm_nonneg _) q) (hL 2)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The far part of the three-link kernel difference.** -/
theorem ker3_far_w {A A' : Matrix I I ℝ} {E E' : Fin 3 → Matrix J J ℝ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hE : ∀ l,‖E l‖ ≤ e) (hE' : ∀ l,‖E' l‖ ≤ e) (R : ℕ) :
    ‖(kerM3 A E-kerM3 A' E')*FJ R‖ ≤ (a^2*e)^2*∑ l,‖(lineM A (E l)-lineM A' (E' l))*FI R‖ := by
  set L := fun l => lineM A (E l)
  set L' := fun l => lineM A' (E' l)
  have hL : ∀ l,‖L l‖ ≤ a^2*e := fun l => (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) (hE l) (norm_nonneg _) (by positivity))
  have hL' : ∀ l,‖L' l‖ ≤ a^2*e := fun l => (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' 2) (hE' l) (norm_nonneg _) (by positivity))
  have q : 0 ≤ a^2*e := by positivity
  have e1 : (kerM3 A E-kerM3 A' E')*FJ R=(momT : Matrix I J ℝ)ᵀ*((cube3 L-cube3 L')*FI R)*momT := by
    simp only [kerM3,← Matrix.mul_sub,← Matrix.sub_mul,Matrix.mul_assoc,momT_far]
    rfl
  rw [e1]
  refine (sandwich_norm _).trans ?_
  rw [cube3_sub,Matrix.add_mul,Matrix.add_mul,(had3_far _ _ _ _ _).1,(had3_far _ _ _ _ _).2.1,
    (had3_far _ _ _ _ _).2.2,Fin.sum_univ_three]
  have t0 : ‖((L 0-L' 0)*FI R) ⊙ L 1 ⊙ L 2‖ ≤ ‖(L 0-L' 0)*FI R‖*((a^2*e)*(a^2*e)) :=
    (had3_norm _ _ _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul (hL 1) (hL 2) (norm_nonneg _) q) (norm_nonneg _))
  have t1 : ‖L' 0 ⊙ ((L 1-L' 1)*FI R) ⊙ L 2‖ ≤ ‖(L 1-L' 1)*FI R‖*((a^2*e)*(a^2*e)) := by
    refine (had3_norm _ _ _).trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_right (hL' 0) (norm_nonneg ((L 1-L' 1)*FI R))) (hL 2)
      (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg ((L 1-L' 1)*FI R)]
  have t2 : ‖L' 0 ⊙ L' 1 ⊙ ((L 2-L' 2)*FI R)‖ ≤ ‖(L 2-L' 2)*FI R‖*((a^2*e)*(a^2*e)) := by
    refine (had3_norm _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul (hL' 0) (hL' 1) (norm_nonneg _) q) (norm_nonneg ((L 2-L' 2)*FI R))
    nlinarith [norm_nonneg ((L 2-L' 2)*FI R)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t0 t1)) t2).trans (le_of_eq ?_))
  ring

/-- **The far part of a return** `KU^T` for any kernel `K`. -/
theorem retK_far_alg {K K' E E' : Matrix J J ℝ} {k : ℝ}
    (hk1 : ‖K‖ ≤ k) (hk2 : ‖K'‖ ≤ k) (hE : ‖E‖ ≤ 1)
    (hEt : Eᵀ=refl*E*refl) (hEt' : E'ᵀ=refl*E'*refl) (r1 R : ℕ) {Kf Λ Φ : ℝ}
    (hK : ‖(K-K')*FJ r1‖ ≤ Kf) (hΛ : ‖((1:Matrix J J ℝ)-FJ r1)*Eᵀ*FJ R‖ ≤ Λ)
    (hΦ : ‖(E-E')*FJ R‖ ≤ Φ) :
    ‖(K*Eᵀ-K'*E'ᵀ)*FJ R‖ ≤ Kf+2*k*Λ+k*Φ := by
  have hk : ‖K-K'‖ ≤ 2*k := (norm_sub_le _ _).trans (by linarith)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk1
  have e : K*Eᵀ-K'*E'ᵀ=(K-K')*Eᵀ+K'*(Eᵀ-E'ᵀ) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [e,Matrix.add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (far_mul _ _ (fun z : J => faceDepth (jSite z)) _ r1 R).trans ?_
    rw [← farP_eq,← farP_eq,opn_tr]
    have := mul_le_mul hK hE (norm_nonneg _) ((norm_nonneg _).trans hK)
    have := mul_le_mul hk hΛ (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg ((K-K')*FJ r1)]
  · have e2 : (Eᵀ-E'ᵀ)*FJ R=refl*((E-E')*FJ R)*refl := by
      have h : (refl*E*refl-refl*E'*refl)*FJ R=refl*(E-E')*(refl*FJ R) := by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      rw [hEt,hEt',h,refl_farP]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc,e2]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hk2 ?_ (norm_nonneg _) hk0)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) refl_norm).trans ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) refl_norm).trans hΦ)

set_option maxHeartbeats 4000000 in
/-- **The weighted three-link return far from the faces**, open slab against the torus, for
three pairs of weights as in `retW_far`. -/
theorem retW3_far {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Fin 3 → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      (∀ l,‖S l‖ ≤ σ) → (∀ l,‖S' l‖ ≤ σ) → (∀ l (r : ℕ),‖(S l-S' l)*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ l (r' r : ℕ),r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S l*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {t : ℝ},0 ≤ t → ∀ R : ℕ,
      ‖(kerM3 (freeRoot n M hν)⁻¹ (fun l => S l*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ-
        kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ)*farP R‖ ≤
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
  set P := (a^2*σ)^2*(3*((σ+2*a*(1+σ))*a+2*a*σ+a*((1+3*σ)*a+2*σ)+a*σ))+2*k+k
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
  have Sfb : ∀ l (r : ℕ),(R:ℝ) ≤ 32*(r:ℝ)+32 → ‖(S l-S' l)*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro l r hR
    refine (hSf l r).trans ?_
    have hx := xb cs c5 (r:ℝ) (Nat.cast_nonneg _) hR
    exact (mul_le_mul hB5 hx (by positivity) hB0).trans hBW
  have Scb : ∀ l (r' r : ℕ),r' ≤ r → (R:ℝ) ≤ 32*((r:ℝ)-r')+32 →
      ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) r')*S l*farP (n:=n) (M:=M) r‖ ≤ Y := by
    intro l r' r hr hR
    refine (hSc l r' r hr).trans ?_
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
  have hX : ∀ l,‖S l*E‖ ≤ σ := fun l =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hS l) hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hX' : ∀ l,‖S' l*E'‖ ≤ σ := fun l =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hS' l) hE' (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hline : ∀ l,‖(lineM U₀⁻¹ (S l*E)-lineM (bareRoot ν n M)⁻¹ (S' l*E'))*farM (faceDepth (n:=n) (M:=M)) r1‖ ≤
      (Y*σ+2*a*((1+σ)*Y))*a+2*a*σ*Y+a*(((1+3*σ)*Y)*a+2*σ*Y)+a*σ*Y := by
    intro l
    have hΦ : ‖(S l*E-S' l*E')*farP (n:=n) (M:=M) p1‖ ≤ (1+3*σ)*Y := by
      refine (weight_far (hS l) (hS' l) hE q p1).trans ?_
      have := Φb p1 (cR0 _ (by omega))
      have := Sfb l q (cR0 _ (by omega))
      have := ΛEb E hEb q p1 l3 (cR _ _ l3 (by omega))
      nlinarith
    have hΛE : ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP (n:=n) (M:=M) p2)*(S l*E)*farP (n:=n) (M:=M) p1‖ ≤ (1+σ)*Y := by
      refine (weight_cut (S l) E p2 q p1).trans ?_
      have h1 := Scb l p2 q l4 (cR _ _ l4 (by omega))
      have h2 := ΛEb E hEb q p1 l3 (cR _ _ l3 (by omega))
      have := mul_le_mul h1 hE (norm_nonneg _) hY
      have := mul_le_mul (hS l) h2 (norm_nonneg _) hσ
      nlinarith
    exact line_far_w ha hσ hA hA' (hX l) (hX' l) p2 p1 r1 hΦ
      (Ψb p2 (cR0 _ (by omega))).1 (Ψb r1 (cR0 _ (by omega))).2 hΛE (ΛFb p1 r1 l2 (cR _ _ l2 (by omega)))
  have hker := (ker3_far_w ha hσ hA hA' hX hX' r1).trans (mul_le_mul_of_nonneg_left
    (show ∑ l,_ ≤ ∑ _l : Fin 3,((Y*σ+2*a*((1+σ)*Y))*a+2*a*σ*Y+a*(((1+3*σ)*Y)*a+2*σ*Y)+a*σ*Y) from
      sum_le_sum fun l _ => hline l) (by positivity))
  have hk1 : ‖kerM3 U₀⁻¹ (fun l => S l*E)‖ ≤ k := kerM3_norm _ _ hA hσ hX
  have hk2 : ‖kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*E')‖ ≤ k := kerM3_norm _ _ hA' hσ hX'
  have hret := retK_far_alg hk1 hk2 hE (oneLeg_transpose hsym t) (per_transpose hν t) r1 R hker
    (ΛEb Eᵀ hEtb r1 R l1 (cR _ _ l1 (by omega))) (Φb R (cR0 _ (by omega)))
  refine hret.trans (le_of_eq ?_)
  simp only [Y,W',G,P,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end
end SlabHeat3D.EulerSum
