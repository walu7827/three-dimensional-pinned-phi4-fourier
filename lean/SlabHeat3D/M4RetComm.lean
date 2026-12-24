import SlabHeat3D.M4DirRetAlg

/-!
# M4: (P2) for trigonometric wave-number factors

directional.tex, (P2): "freezing midpoints and commuting fixed smooth position multipliers costs
`n^{-1}e^{CT_*}`"; proof of le:dir-return: "the truncated diagonal multiplier commuting with `S_h` up
to additive errors". For a trigonometric factor with normal steps at most `R` the commutator with a
Lipschitz position factor is `O(LR/n)` away from the faces (`comm_trig`); a periodic step that wraps
around connects two face bands, which is the additive face-band part. Multipliers with
`σ(-k,-s)=\overline{σ(k,s)}` compose by multiplying symbols (`polMat_mul`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis Fin.CommRing
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem leftEig_ext {A B : Matrix J J ℝ} {μ : SlabGrid n M × Bool → ℂ} (hA : LeftEig pe A μ) (hB : LeftEig pe B μ) :
    A=B := by
  ext x s
  have hc := pe_compl (n:=n) (M:=M)
  have eA := expand hc (fun y => (A y s:ℂ)) x
  have eB := expand hc (fun y => (B y s:ℂ)) x
  have cA : ∀ β,coef pe (fun y => (A y s:ℂ)) β=μ β*conj (pe β s) := fun β => hA β s
  have cB : ∀ β,coef pe (fun y => (B y s:ℂ)) β=μ β*conj (pe β s) := fun β => hB β s
  simp only [cA] at eA; simp only [cB] at eB
  exact_mod_cast eA.trans eB.symm

/-- **Multipliers compose by their symbols.** -/
theorem polMat_mul {σ ρ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β))
    (hρ : ∀ β,ρ (flipB β)=conj (ρ β)) : polMat σ*polMat ρ=polMat (fun β => σ β*ρ β) :=
  leftEig_ext (leftEig_mul (polMat_left hσ) (polMat_left hρ))
    (polMat_left fun β => by simp only [hσ,hρ,map_mul])

/-- **Pairs at a fixed periodic shift**, two functions. -/
theorem pair_count2 (g : I) (f1 f2 : J → ℝ) :
    ∑ x,∑ z,(if jSite z=jSite x-g then f1 x+f2 z else 0)=2*∑ x,f1 x+2*∑ x,f2 x := by
  have s1 : ∀ x,∑ z,(if jSite z=jSite x-g then f1 x else 0)=2*f1 x := fun x => by
    rw [← count_site (jSite x-g),sum_mul]; exact sum_congr rfl fun z _ => by split_ifs <;> ring
  have s2 : ∀ z,∑ x,(if jSite z=jSite x-g then f2 z else 0)=2*f2 z := fun z => by
    rw [← count_site (jSite z+g),sum_mul]; refine sum_congr rfl fun x _ => ?_
    have e : (jSite z=jSite x-g) ↔ (jSite x=jSite z+g) := by
      constructor <;> intro hh
      · rw [hh]; abel
      · rw [hh]; abel
    by_cases hx : jSite x=jSite z+g
    · rw [if_pos (e.mpr hx),if_pos hx]; ring
    · rw [if_neg (fun hh => hx (e.mp hh)),if_neg hx]; ring
  have : ∀ x z,(if jSite z=jSite x-g then f1 x+f2 z else 0)=(if jSite z=jSite x-g then f1 x else 0)+
      (if jSite z=jSite x-g then f2 z else 0) := fun x z => by split_ifs <;> ring
  simp only [this,sum_add_distrib,s1]
  rw [sum_comm]; simp only [s2,← mul_sum]

/-- The face-band indicator. -/
def fInd (R : ℕ) (x : J) : ℝ := if faceDepth (jSite x)<R then 1 else 0

theorem fInd_sq (R : ℕ) (x : J) : fInd (n:=n) (M:=M) R x*fInd R x=fInd R x := by
  unfold fInd; split_ifs <;> ring

theorem fInd_nonneg (R : ℕ) (x : J) : 0 ≤ fInd (n:=n) (M:=M) R x := by unfold fInd; split_ifs <;> norm_num

theorem faceBand_eq (R : ℕ) (y : J → ℝ) : bil (faceBand (n:=n) (M:=M) R) y y=∑ x,fInd R x*y x^2 := by
  rw [faceBand_bil]; refine sum_congr rfl fun x _ => ?_; unfold fInd; split_ifs <;> ring

theorem lay_div_mem (x : J) : ((lay (n:=n) (M:=M) x:ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos n with h0|h0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast lay_le x

/-- **The commutator with a trigonometric factor** (`(P2)`): steps of normal length at most `R`,
`g` `L`-Lipschitz and bounded by `G` on `[0,1]`. -/
theorem comm_trig {κ : Type} [Fintype κ] (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) {g : ℝ → ℝ} {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    (hgL : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g x-g y| ≤ L*|x-y|) (hG : ∀ x ∈ Set.Icc (0:ℝ) 1,|g x| ≤ G)
    (u w : J → ℝ) :
    |bil (posJ g*polMat (trigSym (n:=n) (M:=M) c h)-polMat (trigSym c h)*posJ g) u w| ≤
      (∑ i,∑ s,‖c i s‖)*((L*R/n)*(∑ x,u x^2+∑ x,w x^2)+2*G*(bil (faceBand R) u u+bil (faceBand R) w w)) := by
  set P := polMat (trigSym (n:=n) (M:=M) c h)
  set F := fInd (n:=n) (M:=M) R
  set a := L*R/n
  have ha : 0 ≤ a := by positivity
  have F0 := fInd_nonneg (n:=n) (M:=M) R
  have entry : ∀ x z,|(posJ g*P-P*posJ g : Matrix J J ℝ) x z| ≤ ∑ i,(if jSite z=jSite x-stepOf n M (h i) then
      (∑ s,‖c i s‖)*(a+2*G*(F x*F z)) else 0) := by
    intro x z
    rw [posJ_diag,sub_apply,diagonal_mul,mul_diagonal,mul_comm (P x z),← sub_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (polMat_trig_entry c h x z) (abs_nonneg _)).trans ?_
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    split_ifs with hs
    swap; · simp
    have c0 : 0 ≤ ∑ s,‖c i s‖ := sum_nonneg fun s _ => norm_nonneg _
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ c0
    have hb : (jSite z).1=(jSite x).1-(((h i).1:ℤ):Fin (n+1)) := by rw [hs]; rfl
    rcases fin_step_cases hR (jSite x).1 (jSite z).1 (h i).1 (hh i) hb with sh|fc
    · have : |((lay x:ℝ)/n)-((lay z:ℝ)/n)| ≤ R/n := by
        rw [← sub_div,abs_div,Nat.abs_cast]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have : |((lay x:ℤ):ℝ)-((lay z:ℤ):ℝ)| ≤ R := by
          rw [← Int.cast_sub,← Int.cast_abs,abs_sub_comm]; exact_mod_cast sh
        simpa using this
      have := (hgL _ (lay_div_mem x) _ (lay_div_mem z)).trans (mul_le_mul_of_nonneg_left this hL)
      have e : L*(R/n)=a := by simp only [a]; ring
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hG0) (mul_nonneg (F0 x) (F0 z))
      linarith
    · have fx : F x=1 := by simp only [F,fInd,faceDepth]; rw [if_pos fc.1]
      have fz : F z=1 := by simp only [F,fInd,faceDepth]; rw [if_pos fc.2]
      rw [fx,fz]
      have := abs_sub (g ((lay x:ℝ)/n)) (g ((lay z:ℝ)/n))
      have := hG _ (lay_div_mem x); have := hG _ (lay_div_mem z)
      linarith
  have pt : ∀ i x z,(abs (u x))*(abs (w z))*(if jSite z=jSite x-stepOf n M (h i) then
      (∑ s,‖c i s‖)*(a+2*G*(F x*F z)) else 0) ≤ (∑ s,‖c i s‖)*(if jSite z=jSite x-stepOf n M (h i) then
      (a*(1/2)*u x^2+2*G*((1/2)*(F x*u x^2)))+(a*(1/2)*w z^2+2*G*((1/2)*(F z*w z^2))) else 0) := by
    intro i x z
    have c0 : 0 ≤ ∑ s,‖c i s‖ := sum_nonneg fun s _ => norm_nonneg _
    split_ifs
    swap; · simp
    have q1 : (abs (u x))*(abs (w z)) ≤ (1/2)*u x^2+(1/2)*w z^2 := by
      have := two_mul_le_add_sq (abs (u x)) (abs (w z)); rw [sq_abs,sq_abs] at this; linarith
    have q2 : (abs (u x))*(abs (w z))*(F x*F z) ≤ (1/2)*(F x*u x^2)+(1/2)*(F z*w z^2) := by
      have := two_mul_le_add_sq (F x*abs (u x)) (F z*abs (w z))
      have e1 : (F x*abs (u x))^2=F x*u x^2 := by rw [mul_pow,sq_abs,sq,fInd_sq]
      have e2 : (F z*abs (w z))^2=F z*w z^2 := by rw [mul_pow,sq_abs,sq,fInd_sq]
      rw [e1,e2] at this; nlinarith
    have g2 : 0 ≤ 2*G := by linarith
    have k1 := mul_le_mul_of_nonneg_left q1 ha
    have k2 := mul_le_mul_of_nonneg_left q2 g2
    have : (abs (u x))*(abs (w z))*((∑ s,‖c i s‖)*(a+2*G*(F x*F z)))=(∑ s,‖c i s‖)*
        (a*((abs (u x))*(abs (w z)))+2*G*((abs (u x))*(abs (w z))*(F x*F z))) := by ring
    rw [this]; apply mul_le_mul_of_nonneg_left _ c0; nlinarith
  calc |bil (posJ g*P-P*posJ g) u w| ≤ ∑ x,∑ z,(abs (u x))*(abs (w z))*|(posJ g*P-P*posJ g : Matrix J J ℝ) x z| := by
        unfold bil
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun z _ => le_of_eq ?_))
        rw [abs_mul,abs_mul]; ring
    _ ≤ ∑ x,∑ z,∑ i,(abs (u x))*(abs (w z))*(if jSite z=jSite x-stepOf n M (h i) then
        (∑ s,‖c i s‖)*(a+2*G*(F x*F z)) else 0) := by
        refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (entry x z) (by positivity)
    _ = ∑ i,∑ x,∑ z,(abs (u x))*(abs (w z))*(if jSite z=jSite x-stepOf n M (h i) then
        (∑ s,‖c i s‖)*(a+2*G*(F x*F z)) else 0) := by
        exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    _ ≤ ∑ i,(∑ s,‖c i s‖)*∑ x,∑ z,(if jSite z=jSite x-stepOf n M (h i) then
        (a*(1/2)*u x^2+2*G*((1/2)*(F x*u x^2)))+(a*(1/2)*w z^2+2*G*((1/2)*(F z*w z^2))) else 0) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]; refine sum_le_sum fun x _ => ?_
        rw [mul_sum]; exact sum_le_sum fun z _ => pt i x z
    _ = _ := by
        simp only [pair_count2]
        rw [faceBand_eq,faceBand_eq,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        simp only [sum_add_distrib,← mul_sum]; ring

/-- Schur's weighted bound on any finite index set. -/
theorem weight_conjX {X : Type*} [Fintype X] (U : Matrix X X ℝ) (ρ : X → ℝ) (hρ : ∀ l,0 ≤ ρ l) {A K : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ l,∑ u,(abs (U l u)) ≤ A) (hK : ∀ u,∑ l,ρ l*(abs (U l u)) ≤ K*ρ u) (y : X → ℝ) :
    ∑ l,ρ l*(U *ᵥ y) l^2 ≤ A*K*∑ u,ρ u*y u^2 := by
  have cs : ∀ l,(∑ u,U l u*y u)^2 ≤ A*∑ u,(abs (U l u))*y u^2 := by
    intro l
    have h1 : |∑ u,U l u*y u| ≤ ∑ u,(abs (U l u))*(abs (y u)) :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    have h2 : (∑ u,(abs (U l u))*(abs (y u)))^2 ≤ (∑ u,(abs (U l u)))*∑ u,(abs (U l u))*y u^2 := by
      have key := Finset.sum_mul_sq_le_sq_mul_sq univ (fun u => Real.sqrt (abs (U l u)))
        (fun u => Real.sqrt (abs (U l u))*(abs (y u)))
      have ea : ∀ u,Real.sqrt (abs (U l u))*(Real.sqrt (abs (U l u))*(abs (y u)))=(abs (U l u))*(abs (y u)) := by
        intro u; rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
      have eb : ∀ u,Real.sqrt (abs (U l u))^2=(abs (U l u)) := fun u => Real.sq_sqrt (abs_nonneg _)
      have ec : ∀ u,(Real.sqrt (abs (U l u))*(abs (y u)))^2=(abs (U l u))*y u^2 := by
        intro u; rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
      simp only [ea,eb,ec] at key
      exact key
    have h3 : (∑ u,U l u*y u)^2 ≤ (∑ u,(abs (U l u))*(abs (y u)))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : 0 ≤ ∑ u,(abs (U l u))*y u^2 := sum_nonneg fun u _ => by positivity
    nlinarith [mul_le_mul_of_nonneg_right (hA l) h4]
  calc ∑ l,ρ l*(U *ᵥ y) l^2 ≤ ∑ l,ρ l*(A*∑ u,(abs (U l u))*y u^2) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (cs l) (hρ l)
    _=A*∑ u,(∑ l,ρ l*(abs (U l u)))*y u^2 := by
        simp only [mul_sum,sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun l _ => by ring
    _ ≤ A*∑ u,K*ρ u*y u^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) hA0
        exact mul_le_mul_of_nonneg_right (hK u) (sq_nonneg _)
    _=A*K*∑ u,ρ u*y u^2 := by rw [mul_sum,mul_sum]; exact sum_congr rfl fun u _ => by ring

/-- Two sites joined by a short periodic step. -/
def Near (R : ℕ) (x z : J) : Prop :=
  |(lay (n:=n) (M:=M) z:ℤ)-lay x| ≤ R ∨ (faceDepth (jSite x)<R ∧ faceDepth (jSite z)<R)

theorem trig_near {κ : Type} [Fintype κ] (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) (i : κ) {x z : J} (hs : jSite z=jSite x-stepOf n M (h i)) : Near R x z := by
  have hb : (jSite z).1=(jSite x).1-(((h i).1:ℤ):Fin (n+1)) := by rw [hs]; rfl
  exact fin_step_cases hR (jSite x).1 (jSite z).1 (h i).1 (hh i) hb

/-- **A trigonometric factor preserves a slowly varying weight**: if `ρ_x≤Kρ_z` on short steps,
`∑ρ(σv)^2≤4C^2K∑ρv^2` with `C=∑|c|`. -/
theorem trig_weight {κ : Type} [Fintype κ] (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) {ρ : J → ℝ} (hρ : ∀ x,0 ≤ ρ x) {K : ℝ} (hK : ∀ x z,Near R x z → ρ x ≤ K*ρ z)
    (v : J → ℝ) :
    ∑ x,ρ x*(polMat (trigSym (n:=n) (M:=M) c h) *ᵥ v) x^2 ≤
      (2*∑ i,∑ s,‖c i s‖)*(2*(∑ i,∑ s,‖c i s‖)*K)*∑ x,ρ x*v x^2 := by
  set P := polMat (trigSym (n:=n) (M:=M) c h)
  have c0 : ∀ i,0 ≤ ∑ s,‖c i s‖ := fun i => sum_nonneg fun s _ => norm_nonneg _
  have hA : ∀ x,∑ z,(abs (P x z)) ≤ 2*∑ i,∑ s,‖c i s‖ := by
    intro x
    refine (sum_le_sum fun z _ => polMat_trig_entry c h x z).trans (le_of_eq ?_)
    rw [sum_comm,mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← count_site (jSite x-stepOf n M (h i)),sum_mul]
    exact sum_congr rfl fun z _ => by split_ifs <;> ring
  have hK0 : ∀ z,∑ x,ρ x*(abs (P x z)) ≤ (2*(∑ i,∑ s,‖c i s‖)*K)*ρ z := by
    intro z
    have hp : ∀ x,ρ x*(abs (P x z)) ≤ ∑ i,(if jSite x=jSite z+stepOf n M (h i) then (∑ s,‖c i s‖)*(K*ρ z) else 0) := by
      intro x
      refine (mul_le_mul_of_nonneg_left (polMat_trig_entry c h x z) (hρ x)).trans ?_
      rw [mul_sum]; refine sum_le_sum fun i _ => ?_
      by_cases hs : jSite z=jSite x-stepOf n M (h i)
      · have hx : jSite x=jSite z+stepOf n M (h i) := by rw [hs]; abel
        rw [if_pos hs,if_pos hx,mul_comm]
        exact mul_le_mul_of_nonneg_left (hK x z (trig_near h hR hh i hs)) (c0 i)
      · have hx : ¬ jSite x=jSite z+stepOf n M (h i) := fun hx => hs (by rw [hx]; abel)
        rw [if_neg hs,if_neg hx,mul_zero]
    refine (sum_le_sum fun x _ => hp x).trans (le_of_eq ?_)
    have ci : ∀ i,∑ x,(if jSite x=jSite z+stepOf n M (h i) then (∑ s,‖c i s‖)*(K*ρ z) else 0)=
        2*((∑ s,‖c i s‖)*(K*ρ z)) := by
      intro i
      calc _ = ∑ x,(if jSite x=jSite z+stepOf n M (h i) then (1:ℝ) else 0)*((∑ s,‖c i s‖)*(K*ρ z)) :=
            sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = _ := by rw [← Finset.sum_mul,count_site]
    rw [sum_comm]; simp only [ci]
    rw [← mul_sum,← sum_mul]; ring
  have hA0 : 0 ≤ 2*∑ i,∑ s,‖c i s‖ := by
    have : 0 ≤ ∑ i,∑ s,‖c i s‖ := sum_nonneg fun i (_ : i ∈ univ) => c0 i
    linarith
  exact weight_conjX P ρ hρ hA0 hA hK0 v

/-- The face weight varies slowly: on short steps `w_σ(x)≤e^{σR}w_σ(z)`. -/
theorem faceWt_near {σ : ℝ} (hσ : 0 ≤ σ) {R : ℕ} {x z : J} (hxz : Near R x z) :
    faceWt σ (jSite x) ≤ Real.exp (σ*R)*faceWt σ (jSite z) := by
  unfold faceWt
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have key : (faceDepth (jSite z):ℝ) ≤ faceDepth (jSite x)+R := by
    rcases hxz with sh|fc
    · have hb := lay_le (n:=n) (M:=M) z; have ha := lay_le (n:=n) (M:=M) x
      have e1 : faceDepth (jSite z)=min (lay z) (n-lay z) := rfl
      have e2 : faceDepth (jSite x)=min (lay x) (n-lay x) := rfl
      rw [e1,e2]
      have := abs_le.mp sh
      have : (min (lay z) (n-lay z):ℤ) ≤ min (lay x) (n-lay x)+R := by omega
      exact_mod_cast this
    · have : (faceDepth (jSite z):ℝ) < R := by exact_mod_cast fc.2
      have : (0:ℝ) ≤ faceDepth (jSite x) := Nat.cast_nonneg _
      linarith
  nlinarith

end
end SlabHeat3D
