import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M4: the face-derivative absorption of le:dir-boundary

directional.tex, Lemma le:dir-boundary: with `P_l(y)=ΓB_1^ly` and
`D_BH=B_1^*H+HB_1`, "For every `δ_b>0` there are a bounded self-adjoint
`H_b`, a sum of finitely many quadratic forms in face derivatives,
`h_b=q+1` and `C_b` such that
`C∑_{l≤q}‖P_l(y)‖²≤C_b‖P_0(y)‖²+δ_b‖P_{h_b}(y)‖²+⟨y,D_BH_by⟩`."
Proof: "along `e^{tB_1}y`, `‖P_l‖²=d/dt Re⟨P_{l-1},P_l⟩-Re⟨P_{l-1},P_{l+1}⟩`.
Pay the cross term by `δ/2‖P_{l+1}‖²+1/(2δ)‖P_{l-1}‖²` and absorb half of the
latter by induction with precision `δ`; substituting from low to high orders,
with arbitrary precision at the last step, gives the claim."

Here the time derivative along `e^{tB}y` of `⟨P_{l-1},P_l⟩` is the quadratic
form `⟨y,D_BH_ly⟩` of the symmetric `H_l=((B^{l-1})^*ΓB^l+(B^l)^*ΓB^{l-1})/2`
(`dB_face`), for `Γ` an orthogonal projection. `dir_boundary` is the
absorption, for every `q` and `δ>0` (the constant `C` on the left is absorbed
by applying it with `δ/C` and scaling `C_b`, `H_b`).
-/

namespace SlabHeat3D.FiniteMin
open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `⟨y,D_BHy⟩` with `D_BH=B^*H+HB`. -/
noncomputable def dB (B H : V →L[ℝ] V) (y : V) : ℝ := ⟪y, (adjoint B*H+H*B) y⟫

theorem dB_add (B H₁ H₂ : V →L[ℝ] V) (y : V) : dB B (H₁+H₂) y=dB B H₁ y+dB B H₂ y := by
  simp only [dB,mul_add,add_mul,add_apply,inner_add_right]; ring

theorem dB_smul (B H : V →L[ℝ] V) (c : ℝ) (y : V) : dB B (c • H) y=c*dB B H y := by
  simp only [dB,mul_smul_comm,smul_mul_assoc,← smul_add,smul_apply,real_inner_smul_right]

theorem dB_zero (B : V →L[ℝ] V) (y : V) : dB B 0 y=0 := by simp [dB]

/-- The face readings `P_l(y)=ΓB^ly`. -/
noncomputable def faceP (G B : V →L[ℝ] V) (l : ℕ) (y : V) : V := G ((B^l) y)

/-- `H_l=((B^{l-1})^*ΓB^l+(B^l)^*ΓB^{l-1})/2`. -/
noncomputable def faceH (G B : V →L[ℝ] V) (l : ℕ) : V →L[ℝ] V :=
  (1/2:ℝ) • (adjoint (B^l)*G*B^(l+1)+adjoint (B^(l+1))*G*B^l)

/-- **The derivative identity:** `⟨y,D_BH_{l+1}y⟩=‖P_{l+1}‖²+⟨P_l,P_{l+2}⟩`. -/
theorem dB_face (G B : V →L[ℝ] V) (hG : adjoint G=G) (hGG : G*G=G) (l : ℕ) (y : V) :
    dB B (faceH G B l) y=‖faceP G B (l+1) y‖^2+⟪faceP G B l y, faceP G B (l+2) y⟫ := by
  have hM : ∀ X Z : V →L[ℝ] V,∀ w v,⟪w, (adjoint X*G*Z) v⟫=⟪G (X w), G (Z v)⟫ := by
    intro X Z w v
    change ⟪w, adjoint X (G (Z v))⟫=_
    rw [adjoint_inner_right,← adjoint_inner_right G (X w) (G (Z v)),hG,← mul_apply G G,hGG]
  have hpB : ∀ a : ℕ,(B^a) (B y)=(B^(a+1)) y := fun a => by rw [pow_succ,mul_apply]
  set M1 := adjoint (B^l)*G*B^(l+1)
  set M2 := adjoint (B^(l+1))*G*B^l
  have t1 : ⟪y, (adjoint B*M1) y⟫=‖faceP G B (l+1) y‖^2 := by
    change ⟪y, adjoint B (M1 y)⟫=_
    rw [adjoint_inner_right,hM,hpB,real_inner_self_eq_norm_sq]; rfl
  have t2 : ⟪y, (adjoint B*M2) y⟫=⟪faceP G B l y, faceP G B (l+2) y⟫ := by
    change ⟪y, adjoint B (M2 y)⟫=_
    rw [adjoint_inner_right,hM,hpB,real_inner_comm]; rfl
  have t3 : ⟪y, (M1*B) y⟫=⟪faceP G B l y, faceP G B (l+2) y⟫ := by
    change ⟪y, M1 (B y)⟫=_
    rw [hM,hpB]; rfl
  have t4 : ⟪y, (M2*B) y⟫=‖faceP G B (l+1) y‖^2 := by
    change ⟪y, M2 (B y)⟫=_
    rw [hM,hpB,real_inner_self_eq_norm_sq]; rfl
  simp only [dB,faceH,mul_smul_comm,smul_mul_assoc,add_apply,smul_apply,mul_add,add_mul,
    real_inner_smul_right,inner_add_right]
  rw [t1,t2,t3,t4]; ring

/-- **Lemma le:dir-boundary, second inequality (abstract form).** For every `q`
and `δ>0` there are `C_b≥0` and `H_b` with
`∑_{l≤q}‖P_l(y)‖²≤C_b‖P_0(y)‖²+δ‖P_{q+1}(y)‖²+⟨y,D_BH_by⟩` for all `y`. -/
theorem dir_boundary (G B : V →L[ℝ] V) (hG : adjoint G=G) (hGG : G*G=G) (q : ℕ) :
    ∀ δ>0,∃ C H,0 ≤ C ∧ ∀ y,∑ l ∈ Finset.range (q+1),‖faceP G B l y‖^2 ≤
      C*‖faceP G B 0 y‖^2+δ*‖faceP G B (q+1) y‖^2+dB B H y := by
  induction q with
  | zero =>
    intro δ hδ
    refine ⟨1,0,zero_le_one,fun y => ?_⟩
    rw [dB_zero,Finset.sum_range_one]
    nlinarith [sq_nonneg ‖faceP G B 1 y‖]
  | succ q ih =>
    intro δ hδ
    set d := min δ 1/4 with hd
    have hd0 : 0<d := by positivity
    have hd1 : d ≤ 1/4 := by rw [hd]; have := min_le_right δ 1; linarith
    have hdδ : (1+2*d)*(2*d) ≤ δ := by
      have : d ≤ δ/4 := by rw [hd]; have := min_le_left δ 1; linarith
      nlinarith
    obtain ⟨C',H',hC',h'⟩ := ih (2*d) (by positivity)
    refine ⟨C'+(1+2*d)*(C'/(2*d)),H'+(1+2*d) • ((2:ℝ) • faceH G B q+(1/(2*d)) • H'),by positivity,
      fun y => ?_⟩
    set A := ‖faceP G B (q+1) y‖^2
    have hS := h' y
    -- `A=⟨D_BH_q⟩-⟨P_q,P_{q+2}⟩`
    have hid := dB_face G B hG hGG q y
    have cross : -⟪faceP G B q y, faceP G B (q+2) y⟫ ≤
        d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2 := by
      have cs := abs_real_inner_le_norm (faceP G B q y) (faceP G B (q+2) y)
      have am : ‖faceP G B q y‖*‖faceP G B (q+2) y‖ ≤ d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2 := by
        have : 0 ≤ (2*d*‖faceP G B (q+2) y‖-‖faceP G B q y‖)^2/(4*d) := by positivity
        have e : (2*d*‖faceP G B (q+2) y‖-‖faceP G B q y‖)^2/(4*d)=
            d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2-‖faceP G B q y‖*‖faceP G B (q+2) y‖ := by
          field_simp; ring
        linarith
      linarith [neg_abs_le ⟪faceP G B q y, faceP G B (q+2) y⟫]
    have hPq : ‖faceP G B q y‖^2 ≤ ∑ l ∈ Finset.range (q+1),‖faceP G B l y‖^2 :=
      Finset.single_le_sum (f:=fun l => ‖faceP G B l y‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hq4 : 1/(4*d)*‖faceP G B q y‖^2 ≤ 1/(4*d)*(C'*‖faceP G B 0 y‖^2+2*d*A+dB B H' y) :=
      mul_le_mul_of_nonneg_left (hPq.trans hS) (by positivity)
    have hA : A ≤ 2*dB B (faceH G B q) y+2*d*‖faceP G B (q+2) y‖^2+C'/(2*d)*‖faceP G B 0 y‖^2+
        1/(2*d)*dB B H' y := by
      have e : 1/(4*d)*(C'*‖faceP G B 0 y‖^2+2*d*A+dB B H' y)=
          C'/(4*d)*‖faceP G B 0 y‖^2+A/2+1/(4*d)*dB B H' y := by field_simp; ring
      rw [e] at hq4
      have e2 : C'/(2*d)=2*(C'/(4*d)) := by field_simp; ring
      have e3 : 1/(2*d)=2*(1/(4*d)) := by field_simp; ring
      rw [e2,e3]
      have : A=dB B (faceH G B q) y-⟪faceP G B q y, faceP G B (q+2) y⟫ := by
        change ‖faceP G B (q+1) y‖^2=_; linarith
      linarith
    rw [Finset.sum_range_succ,dB_add,dB_smul,dB_add,dB_smul,dB_smul]
    have h12 : (1+2*d)*A ≤ (1+2*d)*(2*dB B (faceH G B q) y+2*d*‖faceP G B (q+2) y‖^2+
        C'/(2*d)*‖faceP G B 0 y‖^2+1/(2*d)*dB B H' y) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hδP : (1+2*d)*(2*d)*‖faceP G B (q+2) y‖^2 ≤ δ*‖faceP G B (q+2) y‖^2 :=
      mul_le_mul_of_nonneg_right hdδ (sq_nonneg _)
    change _+A ≤ _
    nlinarith

end SlabHeat3D.FiniteMin
