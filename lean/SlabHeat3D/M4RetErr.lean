import SlabHeat3D.M4RetFric

/-!
# M4: le:dir-return, one leg: the realization error against the friction multiplier

directional.tex, realization: "On the tensors `Z_i` the two differ by `η_*`"; proof of le:dir-return:
"errors paid in operator norm on the marked leg multiply `‖Y_h‖^2` directly". For `E=S-[a]`, known as a
form (`|⟨y,Ey⟩|≤α‖y‖^2+β‖y‖^2_w`) and in operator norm, the pairing `⟨v,EDv⟩` with the friction
multiplier `D` splits along a trigonometric approximation `D'` of `D`: `D'` moves the face weight by a
fixed factor (`trig_weight`), and the remainder is paid in operator norm (`real_err`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem bil_vadd_left {X : Type*} [Fintype X] (E : Matrix X X ℝ) (a b c : X → ℝ) :
    bil E (a+b) c=bil E a c+bil E b c := by
  unfold bil; rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by simp only [Pi.add_apply]; ring

theorem bil_vadd_right {X : Type*} [Fintype X] (E : Matrix X X ℝ) (a b c : X → ℝ) :
    bil E c (a+b)=bil E c a+bil E c b := by
  unfold bil; rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by simp only [Pi.add_apply]; ring

theorem bil_vneg_left {X : Type*} [Fintype X] (E : Matrix X X ℝ) (a c : X → ℝ) : bil E (-a) c=-bil E a c := by
  unfold bil; simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem bil_vneg_right {X : Type*} [Fintype X] (E : Matrix X X ℝ) (a c : X → ℝ) : bil E c (-a)=-bil E c a := by
  unfold bil; simp only [Pi.neg_apply,mul_neg,sum_neg_distrib]

/-- **Polarization under a form bound**: `|⟨x,Ey⟩|≤\frac12(Q(x)+Q(y))` for symmetric `E` with
`|⟨y,Ey⟩|≤Q(y)`, `Q(y)=α‖y‖^2+β∑w y^2`. -/
theorem pol_le {X : Type*} [Fintype X] {E : Matrix X X ℝ} (hE : Eᵀ=E) {α β : ℝ} (w : X → ℝ)
    (hQ : ∀ y,|bil E y y| ≤ α*∑ x,y x^2+β*∑ x,w x*y x^2) (a b : X → ℝ) :
    |bil E a b| ≤ (1/2)*((α*∑ x,a x^2+β*∑ x,w x*a x^2)+(α*∑ x,b x^2+β*∑ x,w x*b x^2)) := by
  have sym : bil E b a=bil E a b := by rw [← bil_transpose,hE]
  have e : bil E (a+b) (a+b)-bil E (a-b) (a-b)=4*bil E a b := by
    rw [sub_eq_add_neg a b]
    simp only [bil_vadd_left,bil_vadd_right,bil_vneg_left,bil_vneg_right,sym]; ring
  have q1 := hQ (a+b); have q2 := hQ (a-b)
  have s1 : ∑ x,(a+b) x^2+∑ x,(a-b) x^2=2*∑ x,a x^2+2*∑ x,b x^2 := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  have s2 : ∑ x,w x*(a+b) x^2+∑ x,w x*(a-b) x^2=2*∑ x,w x*a x^2+2*∑ x,w x*b x^2 := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  have : |4*bil E a b| ≤ |bil E (a+b) (a+b)|+|bil E (a-b) (a-b)| := by
    rw [← e]; exact abs_sub _ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at this
  have : α*(∑ x,(a+b) x^2+∑ x,(a-b) x^2)+β*(∑ x,w x*(a+b) x^2+∑ x,w x*(a-b) x^2)=
      2*((α*∑ x,a x^2+β*∑ x,w x*a x^2)+(α*∑ x,b x^2+β*∑ x,w x*b x^2)) := by rw [s1,s2]; ring
  nlinarith

/-- `‖σv‖^2≤S^2‖v‖^2`. -/
theorem polMat_vec {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) (v : J → ℝ) :
    ∑ x,(polMat σ *ᵥ v) x^2 ≤ S^2*∑ x,v x^2 := by
  have e : polMat σ=(polMat (fun β => conj (σ β)))ᵀ := by
    rw [polMat_transpose]; simp only [Complex.conj_conj]
  rw [e]; exact polMat_tvec (fun β => by rw [Complex.norm_conj]; exact hS β) hS0 v

/-- **The realization error against the friction multiplier** (one leg). -/
theorem real_err {κ : Type} [Fintype κ] (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) {R : ℕ} (hR : 2*R<n+1)
    (hh : ∀ i,|(h i).1| ≤ R) {E : Matrix J J ℝ} (hE : Eᵀ=E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (w : J → ℝ) (hw : ∀ x,0 ≤ w x) {K : ℝ} (hK : ∀ x z,Near R x z → w x ≤ K*w z)
    (hQ : ∀ y,|bil E y y| ≤ α*∑ x,y x^2+β*∑ x,w x*y x^2) {Eb : ℝ} (hEb0 : 0 ≤ Eb)
    (hEb : ∀ x y,|bil E x y| ≤ (Eb/2)*(∑ z,x z^2+∑ z,y z^2)) {ρ : SlabGrid n M × Bool → ℂ} {ε : ℝ} (hε : 0<ε)
    (hρτ : ∀ β,‖ρ β-trigSym c h β‖ ≤ ε) (v : J → ℝ) :
    |bil E v (polMat ρ *ᵥ v)| ≤ (Eb*ε+(1/2)*α*(1+4*(∑ i,∑ s,‖c i s‖)^2))*∑ x,v x^2+
      (1/2)*β*(1+4*(∑ i,∑ s,‖c i s‖)^2*K)*∑ x,w x*v x^2 := by
  set P := polMat (trigSym (n:=n) (M:=M) c h)
  set D := polMat (fun β => ρ β-trigSym (n:=n) (M:=M) c h β)
  set Cs := ∑ i,∑ s,‖c i s‖
  have hsplit : polMat ρ=P+D := by
    have := polMat_sub (n:=n) (M:=M) ρ (trigSym c h)
    have e : (ρ-trigSym (n:=n) (M:=M) c h)=fun β => ρ β-trigSym (n:=n) (M:=M) c h β := rfl
    rw [e] at this; simp only [D,P,← this]; abel
  rw [hsplit,add_mulVec,bil_vadd_right]
  refine (abs_add_le _ _).trans ?_
  set V := ∑ x,v x^2
  set W := ∑ x,w x*v x^2
  have hV : 0 ≤ V := sum_nonneg fun z _ => sq_nonneg _
  have hW : 0 ≤ W := sum_nonneg fun z _ => mul_nonneg (hw z) (sq_nonneg _)
  -- the trigonometric part, by polarization and the weight move
  have p1 := pol_le hE w hQ v (P *ᵥ v)
  have m1 := trig_weight (n:=n) (M:=M) c h hR hh (ρ:=fun _ => (1:ℝ)) (fun _ => zero_le_one) (K:=1)
    (fun _ _ _ => by norm_num) v
  have m2 := trig_weight (n:=n) (M:=M) c h hR hh hw hK v
  simp only [one_mul,mul_one] at m1
  have k1 : α*∑ x,(P *ᵥ v) x^2 ≤ α*(4*Cs^2*V) := by
    apply mul_le_mul_of_nonneg_left _ hα
    have e : (2*Cs)*(2*Cs)*V=4*Cs^2*V := by ring
    rw [← e]; exact m1
  have k2 : β*∑ x,w x*(P *ᵥ v) x^2 ≤ β*(4*Cs^2*K*W) := by
    apply mul_le_mul_of_nonneg_left _ hβ
    have e : (2*Cs)*(2*Cs*K)*W=4*Cs^2*K*W := by ring
    rw [← e]; exact m2
  -- the remainder, in operator norm with the scaling `√ε`
  set t := Real.sqrt ε
  have ht : 0<t := Real.sqrt_pos.mpr hε
  have htt : t^2=ε := Real.sq_sqrt hε.le
  have hD := polMat_vec (n:=n) (M:=M) (σ:=fun β => ρ β-trigSym (n:=n) (M:=M) c h β) hρτ hε.le v
  have q := hEb (fun z => t*v z) (fun z => t⁻¹*(D *ᵥ v) z)
  rw [bil_scale _ ht.ne'] at q
  have s1 : ∑ z,(t*v z)^2=ε*V := by rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_pow,htt]
  have s2 : ∑ z,(t⁻¹*(D *ᵥ v) z)^2=ε⁻¹*∑ z,(D *ᵥ v) z^2 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_pow,inv_pow,htt]
  rw [s1,s2] at q
  have q2 : ε⁻¹*∑ z,(D *ᵥ v) z^2 ≤ ε*V := by
    calc ε⁻¹*∑ z,(D *ᵥ v) z^2 ≤ ε⁻¹*(ε^2*V) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = ε*V := by field_simp
  have q3 : |bil E v (D *ᵥ v)| ≤ Eb*ε*V := by
    refine q.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add_left q2 (ε*V)) (by positivity : (0:ℝ) ≤ Eb/2)
    linarith
  have : (1/2)*((α*V+β*W)+(α*∑ x,(P *ᵥ v) x^2+β*∑ x,w x*(P *ᵥ v) x^2)) ≤
      (1/2)*α*(1+4*Cs^2)*V+(1/2)*β*(1+4*Cs^2*K)*W := by nlinarith
  nlinarith

end
end SlabHeat3D
