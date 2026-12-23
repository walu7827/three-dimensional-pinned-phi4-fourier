import SlabHeat3D.M4OffNorm
import SlabHeat3D.M4Tensor

/-!
# M4: the polynomial `𝒫_j` of (gr-P) and the cost of its expansion

growing.tex (gr-P): `𝒫_j=∑_{i=1}^j∑_{ν,z}a_{νz}(S_zU(H+τ_ν))_i∏_{l≠i}U(H)_l`, with
`S_z` the transverse translation. le:gr-cost, "Consequently, expanding (gr-P)
into products of one-leg factors and summing all offsets absolutely costs at
most `exp(C(j+1)log(2+T))`."

Here: the offset norm bounds a one-leg operator on tensors (Schur test with the
row and column sums, `legOp_off`), a transverse translation is an isometry on a
leg, so each expanded term costs at most `|a|∏‖U(t_l)‖_off`, and
`‖𝒫_j‖≤j(∑|a|)K^j` when `‖U(t)‖_off≤K` on `[0,2H]` (`gr_P_norm`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **Schur test** with the offset norm. -/
theorem schur_off (A : Matrix J J ℝ) (v : J → ℝ) :
    ∑ c,(∑ s,A c s*v s)^2 ≤ offNorm A^2*∑ c,v c^2 := by
  have hr := offNorm_row A
  have hc := offNorm_col A
  have h0 : 0 ≤ offNorm A := (Finset.sum_nonneg fun b _ => abs_nonneg (A (Sum.inl 0) b)).trans (hr _)
  have row : ∀ c,(∑ s,A c s*v s)^2 ≤ offNorm A*∑ s,(abs (A c s))*v s^2 := by
    intro c
    have cs : (∑ s,(abs (A c s))*(abs (v s)))^2 ≤ (∑ s,(abs (A c s)))*∑ s,(abs (A c s))*v s^2 := by
      have := real_inner_le_norm (F:=EuclideanSpace ℝ J)
        (WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))) (WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))*(abs (v s)))
      have e1 : ∀ s,Real.sqrt (abs (A c s))*(Real.sqrt (abs (A c s))*(abs (v s)))=(abs (A c s))*(abs (v s)) := fun s => by
        rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ s,(Real.sqrt (abs (A c s))*(abs (v s)))^2=(abs (A c s))*v s^2 := fun s => by
        rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
      have i1 : inner ℝ (WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))) (WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))*(abs (v s)))
          =∑ s,(abs (A c s))*(abs (v s)) := by
        simp only [PiLp.inner_apply,rinner]; exact sum_congr rfl fun s _ => by rw [mul_comm,← e1 s]; ring
      rw [i1] at this
      have n1 : ‖(WithLp.toLp 2 fun s => Real.sqrt (abs (A c s)) : EuclideanSpace ℝ J)‖^2=∑ s,(abs (A c s)) := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.sq_sqrt (abs_nonneg _)]
      have n2 : ‖(WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))*(abs (v s)) : EuclideanSpace ℝ J)‖^2=∑ s,(abs (A c s))*v s^2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs,sq_abs]; exact sum_congr rfl fun s _ => e2 s
      have p0 : 0 ≤ ∑ s,(abs (A c s))*(abs (v s)) := sum_nonneg fun s _ => by positivity
      calc (∑ s,(abs (A c s))*(abs (v s)))^2 ≤ (‖(WithLp.toLp 2 fun s => Real.sqrt (abs (A c s)) : EuclideanSpace ℝ J)‖*
            ‖(WithLp.toLp 2 fun s => Real.sqrt (abs (A c s))*(abs (v s)) : EuclideanSpace ℝ J)‖)^2 :=
            pow_le_pow_left₀ p0 this 2
        _ = _ := by rw [mul_pow,n1,n2]
    have ab : (abs (∑ s,A c s*v s)) ≤ ∑ s,(abs (A c s))*(abs (v s)) :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s _ => abs_mul _ _))
    have : (∑ s,A c s*v s)^2 ≤ (∑ s,(abs (A c s))*(abs (v s)))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ab 2
    refine this.trans (cs.trans ?_)
    exact mul_le_mul_of_nonneg_right (hr c) (sum_nonneg fun s _ => by positivity)
  calc ∑ c,(∑ s,A c s*v s)^2 ≤ ∑ c,offNorm A*∑ s,(abs (A c s))*v s^2 := sum_le_sum fun c _ => row c
    _ = offNorm A*∑ s,(∑ c,(abs (A c s)))*v s^2 := by
        rw [← mul_sum,sum_comm]; congr 1; exact sum_congr rfl fun s _ => by rw [sum_mul]
    _ ≤ offNorm A*∑ s,offNorm A*v s^2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hc s) (sq_nonneg _)) h0
    _ = _ := by rw [← mul_sum]; ring

theorem offNorm_nonneg (A : Matrix J J ℝ) : 0 ≤ offNorm A :=
  (Finset.sum_nonneg fun b _ => abs_nonneg (A (Sum.inl 0) b)).trans (offNorm_row A _)

/-- **A one-leg operator is bounded by the offset norm.** -/
theorem legOp_off {j : ℕ} (A : Matrix J J ℝ) (r : Fin j) : ‖legOp A r‖ ≤ offNorm A :=
  ContinuousLinearMap.opNorm_le_bound _ (offNorm_nonneg A) fun K =>
    norm_legOp_le A r (offNorm_nonneg A) (schur_off A) K

/-- Transverse translation of a coordinate. -/
def shiftCoord (z : ℤ × ℤ) : J → J :=
  Sum.map (fun x => (x.1,x.2+((z.1:ZMod M),(z.2:ZMod M)))) (fun x => (x.1,x.2+((z.1:ZMod M),(z.2:ZMod M))))

def shiftEquiv (z : ℤ × ℤ) : J ≃ J where
  toFun := shiftCoord z
  invFun := shiftCoord (-z)
  left_inv b := by
    rcases b with x|x <;> simp only [shiftCoord,Sum.map_inl,Sum.map_inr,Prod.fst_neg,Prod.snd_neg,Int.cast_neg] <;>
      rw [add_assoc] <;> simp [Prod.mk_zero_zero]
  right_inv b := by
    rcases b with x|x <;> simp only [shiftCoord,Sum.map_inl,Sum.map_inr,Prod.fst_neg,Prod.snd_neg,Int.cast_neg] <;>
      rw [add_assoc] <;> simp [Prod.mk_zero_zero]

/-- **The transverse translation** `S_z` as a matrix. -/
def tShift (z : ℤ × ℤ) : Matrix J J ℝ := fun b c => if c=shiftCoord z b then 1 else 0

theorem tShift_mulVec (z : ℤ × ℤ) (v : J → ℝ) (c : J) : ∑ s,tShift z c s*v s=v (shiftCoord z c) := by
  unfold tShift; simp

/-- A translation is a contraction on a leg. -/
theorem legOp_tShift {j : ℕ} (z : ℤ × ℤ) (r : Fin j) : ‖legOp (tShift (n:=n) (M:=M) z) r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun K => ?_
  have := norm_legOp_le (tShift (n:=n) (M:=M) z) r zero_le_one (fun v => ?_) K
  · simpa using this
  · simp only [tShift_mulVec,one_pow,one_mul]
    exact le_of_eq ((shiftEquiv z).sum_comp (fun c => v c^2))

/-- The leg matrices of one expanded term: `S_zU(H+τ)` on the marked leg `i`, `U(H)` elsewhere. -/
def termMat (U : Matrix I I ℝ) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) : Matrix J J ℝ :=
  if l=i then tShift z*oneLegMat U (H+τ) else oneLegMat U H

/-- One expanded term `(S_zU(H+τ))_i∏_{l≠i}U(H)_l`. -/
def termOp (U : Matrix I I ℝ) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i : Fin j) : Ten J j →L[ℝ] Ten J j :=
  ((List.finRange j).map fun l => legOp (termMat U H τ z i l) l).prod

/-- **The polynomial (gr-P)** for a family `(a,τ,z)` indexed by `ι`. -/
def grP {ι : Type*} [Fintype ι] (U : Matrix I I ℝ) (H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ) :
    Ten J j →L[ℝ] Ten J j :=
  ∑ i : Fin j,∑ ν : ι,a ν • termOp U H (τ ν) (z ν) i

theorem norm_list_prod_le {E : Type*} [NormedRing E] [NormOneClass E] (L : List E) :
    ‖L.prod‖ ≤ (L.map norm).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
      rw [List.prod_cons,List.map_cons,List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **Cost of one expanded term.** -/
theorem termOp_norm (U : Matrix I I ℝ) {H τ K : ℝ} (z : ℤ × ℤ) {j : ℕ} (i : Fin j)
    (hK : offNorm (oneLegMat U H) ≤ K) (hK' : offNorm (oneLegMat U (H+τ)) ≤ K) :
    ‖termOp U H τ z i‖ ≤ K^j := by
  unfold termOp
  refine (norm_list_prod_le _).trans ?_
  rw [List.map_map]
  have hb : ∀ l : Fin j,‖legOp (termMat U H τ z i l) l‖ ≤ K := by
    intro l
    unfold termMat
    split_ifs
    · rw [← legOp_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul (legOp_tShift z l) (legOp_off _ l) (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul]; exact hK'))
    · exact (legOp_off _ l).trans hK
  have K0 : 0 ≤ K := (offNorm_nonneg _).trans hK
  rw [← Fin.prod_univ_def]
  calc ∏ l : Fin j,((fun x => ‖x‖) ∘ fun l => legOp (termMat U H τ z i l) l) l ≤ ∏ _l : Fin j,K :=
        Finset.prod_le_prod (fun x _ => norm_nonneg _) (fun x _ => hb x)
    _ = K^j := by simp

/-- **le:gr-cost, "Consequently"**: `‖𝒫_j‖≤j(∑|a|)K^j` when `‖U(t)‖_off≤K` for the
times `H` and `H+τ_ν`. -/
theorem gr_P_norm {ι : Type*} [Fintype ι] (U : Matrix I I ℝ) {H K : ℝ} (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ)
    (hK : offNorm (oneLegMat U H) ≤ K) (hK' : ∀ ν,offNorm (oneLegMat U (H+τ ν)) ≤ K) :
    ‖grP (n:=n) (M:=M) U H a τ z j‖ ≤ j*(∑ ν,|a ν|)*K^j := by
  unfold grP
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Fin j,‖∑ ν,a ν • termOp U H (τ ν) (z ν) i‖ ≤ (∑ ν,|a ν|)*K^j := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun ν _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (termOp_norm U (z ν) i hK (hK' ν)) (abs_nonneg _)
  refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- **le:gr-cost, "Consequently", concretely**: for the self-consistent open-slab
propagation, `H=T^{C_0}`, a family with `∑|a|≤T^{C_0}` and `|τ_ν|≤T^{C_0}`,
`‖𝒫_j‖≤exp(C(j+1)log(2+T))`, uniformly in `n,M,ε`. -/
theorem gr_P_cost {ν : ℝ} (hν : 0<ν) (C0 : ℝ) (hC0 : 0 ≤ C0) : ∃ C : ℝ,∀ T : ℝ,2 ≤ T →
    ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ),
    ∑ i,|a i| ≤ T^C0 → (∀ i,|τ i| ≤ T^C0) → ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
    ‖grP (n:=n) (M:=M) (hartreeEnergyRoot n M hν zero_le_one hε hs) (T^C0) a τ z j‖ ≤
      Real.exp (C*(j+1)*Real.log (2+T)) := by
  obtain ⟨κ,μ,hκ,hμ,hf⟩ := gr_cost_flow hν
  set c := (2*(1+2/μ))^3
  set A := 4*(Real.exp 1*(2*(4*κ/μ+2))^3+c)
  have c1 : 1 ≤ c := by
    have h2 : 1 ≤ 2*(1+2/μ) := by have := div_pos two_pos hμ; linarith
    exact one_le_pow₀ h2
  have A1 : 1 ≤ A := by
    have := Real.exp_pos 1
    have : 0 ≤ (2*(4*κ/μ+2))^3 := by positivity
    have : 0 ≤ Real.exp 1*(2*(4*κ/μ+2))^3 := by positivity
    show 1 ≤ 4*(Real.exp 1*(2*(4*κ/μ+2))^3+c)
    linarith
  set b := Real.logb 2 A+3*(C0+1)
  have b0 : 0 ≤ b := by unfold b; have := Real.logb_nonneg (b:=2) (by norm_num) A1; linarith
  refine ⟨1+b+C0,fun T hT ι _ a τ z j ha hτ n M _ ε hε hs => ?_⟩
  have T0 : 0 ≤ T := by linarith
  have T1 : 1 ≤ T := by linarith
  set H := T^C0
  have H0 : 0 ≤ H := by positivity
  have H1 : 1 ≤ H := Real.one_le_rpow T1 hC0
  set X := 2+T
  have X2 : 2 ≤ X := by unfold X; linarith
  have X0 : 0<X := by linarith
  -- the one-leg bound on `[0,2H]`
  have hK : ∀ t,0 ≤ t → t ≤ 2*H → offNorm (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t) ≤ A*(1+H)^3 := by
    intro t t0 t2
    refine (hf n M hε hs t0).trans ?_
    have m1 : 2*(2*(t*κ)/μ+2) ≤ 2*(4*κ/μ+2)*(1+H) := by
      have : 2*(t*κ)/μ ≤ 4*κ/μ*H := by
        rw [div_le_iff₀ hμ]; field_simp; nlinarith
      have : 0 ≤ 4*κ/μ := by positivity
      nlinarith
    have m3 : (2*(2*(t*κ)/μ+2))^3 ≤ (2*(4*κ/μ+2))^3*(1+H)^3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) m1 3
    have h3 : 1 ≤ (1+H)^3 := one_le_pow₀ (by linarith)
    unfold A
    have := Real.exp_pos 1
    nlinarith
  -- `1+H≤X^{C0+1}`
  have hHX : 1+H ≤ X^(C0+1) := by
    rw [Real.rpow_add X0,Real.rpow_one]
    have : H ≤ X^C0 := Real.rpow_le_rpow T0 (by unfold X; linarith) hC0
    have : 1 ≤ X^C0 := Real.one_le_rpow (by linarith) hC0
    nlinarith
  have hAX : A ≤ X^(Real.logb 2 A) := by
    calc A=(2:ℝ)^(Real.logb 2 A) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) X2 (Real.logb_nonneg (by norm_num) A1)
  have hKX : A*(1+H)^3 ≤ X^b := by
    unfold b
    rw [Real.rpow_add X0]
    have : (1+H)^3 ≤ X^(3*(C0+1)) := by
      rw [show (3:ℝ)*(C0+1)=(C0+1)*((3:ℕ):ℝ) by push_cast; ring,Real.rpow_mul X0.le,Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hHX 3
    exact mul_le_mul hAX this (by positivity) (by positivity)
  have hP := gr_P_norm (n:=n) (M:=M) (hartreeEnergyRoot n M hν zero_le_one hε hs) a τ z j
    ((hK H H0 (by linarith)).trans hKX)
    (fun i => (hK (H+τ i) (by have := hτ i; rw [abs_le] at this; linarith)
      (by have := hτ i; rw [abs_le] at this; linarith)).trans hKX)
  refine hP.trans ?_
  have hj : (j:ℝ) ≤ X^(j:ℝ) := by
    rw [Real.rpow_natCast]
    calc (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ X^j := pow_le_pow_left₀ (by norm_num) X2 j
  have hS : ∑ i,|a i| ≤ X^C0 := ha.trans (Real.rpow_le_rpow T0 (by unfold X; linarith) hC0)
  have hKj : (X^b)^j=X^(b*j) := by rw [← Real.rpow_natCast,← Real.rpow_mul X0.le]
  have eX : Real.exp ((1+b+C0)*(j+1)*Real.log X)=X^((1+b+C0)*(j+1)) := by
    rw [Real.rpow_def_of_pos X0]; ring_nf
  rw [eX]
  have e1 : (j:ℝ)*(∑ i,|a i|)*(X^b)^j ≤ X^(j:ℝ)*X^C0*X^(b*j) := by
    rw [hKj]
    exact mul_le_mul (mul_le_mul hj hS (by positivity) (by positivity)) (le_refl _) (by positivity) (by positivity)
  refine e1.trans ?_
  rw [← Real.rpow_add X0,← Real.rpow_add X0,Real.rpow_le_rpow_left_iff (by linarith)]
  have : (0:ℝ) ≤ j := by positivity
  nlinarith

end

end SlabHeat3D
