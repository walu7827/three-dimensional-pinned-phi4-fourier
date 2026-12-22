import SlabHeat3D.QuietHS
import SlabHeat3D.Bulk205Kernel
import SlabHeat3D.ReturnPermutations

/-! # M3, Lemma le:fibre: the return operator at a fixed time

At a fixed time the pairing of the return with two quadratic
coefficients is the finite sum over the sixteen pairings; it is the
Hilbert–Schmidt pairing with one explicit output matrix `retOut`: three
common-site legs paired with three common-site legs (`24`), or two paired
and two crossing (`72`). Reversing the one-leg propagator exchanges the
two arguments, so the same formula computes `D_n` and `D_n^*`.

On inputs that vanish in face bands, `retOut` may be computed with the
matched periodic operators (last claim of Lemma le:fibre).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

section one
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The real Hilbert–Schmidt pairing. -/
def hsIn (X Y : Matrix ι κ ℝ) : ℝ := ∑ a,∑ b,X a b*Y a b

theorem hsIn_trace (X Y : Matrix ι κ ℝ) : hsIn X Y=trace (Xᵀ*Y) := by
  unfold hsIn; rw [sum_comm]
  simp only [trace,diag_apply,mul_apply,transpose_apply]

theorem hsIn_comm (X Y : Matrix ι κ ℝ) : hsIn X Y=hsIn Y X :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem hsIn_tr (X Y : Matrix ι κ ℝ) : hsIn Xᵀ Yᵀ=hsIn X Y := by
  unfold hsIn; rw [sum_comm]; rfl

theorem hsIn_le (X Y : Matrix ι κ ℝ) : |hsIn X Y|≤hsN X*hsN Y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (hsN_nonneg _) (hsN_nonneg _))
  rw [mul_pow,hsN_sq,hsN_sq]
  unfold hsIn
  simp only [←Fintype.sum_prod_type' (f:=fun a b => X a b*Y a b),
    ←Fintype.sum_prod_type' (f:=fun a b => X a b^2),←Fintype.sum_prod_type' (f:=fun a b => Y a b^2)]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem hsIn_sub (X Y Z : Matrix ι κ ℝ) : hsIn X (Y-Z)=hsIn X Y-hsIn X Z := by
  simp only [hsIn,sub_apply,mul_sub,sum_sub_distrib]

theorem hsIn_add (X Y Z : Matrix ι κ ℝ) : hsIn X (Y+Z)=hsIn X Y+hsIn X Z := by
  simp only [hsIn,add_apply,mul_add,sum_add_distrib]

theorem hsIn_smul (c : ℝ) (X Y : Matrix ι κ ℝ) : hsIn X (c • Y)=c*hsIn X Y := by
  simp only [hsIn,smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Position correlations between two sites. -/
def posZ (F : Matrix ι κ ℝ) (E : Matrix κ κ ℝ) : Matrix ι ι ℝ := F*E*Fᵀ

/-- The output matrix of the return at a fixed time; `F` reads positions,
`T` momenta and `E` propagates. -/
def retOut (F T : Matrix ι κ ℝ) (E Y : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (24:ℝ) • (E*Y*(Tᵀ*(posZ F E ⊙ posZ F E ⊙ posZ F E)*T)ᵀ)+
  (72:ℝ) • (E*Fᵀ*((posZ F E ⊙ posZ F E) ⊙ (F*E*Y*Tᵀ))ᵀ*T)

/-- The sixteen pairings as a form. -/
def retForm (F T : Matrix ι κ ℝ) (E X Y : Matrix κ κ ℝ) : ℝ :=
  24*hsIn (posZ F E ⊙ posZ F E ⊙ posZ F E) (T*Xᵀ*E*Y*Tᵀ)+
  72*hsIn ((posZ F E ⊙ posZ F E) ⊙ (F*E*Y*Tᵀ)) (T*Xᵀ*E*Fᵀ)

theorem ret_form_out (F T : Matrix ι κ ℝ) (E X Y : Matrix κ κ ℝ) :
    retForm F T E X Y=hsIn X (retOut F T E Y) := by
  have move (K : Matrix ι ι ℝ) (N : Matrix κ ι ℝ) : hsIn K (T*Xᵀ*N)=hsIn X (N*Kᵀ*T) := by
    rw [hsIn_trace,hsIn_trace]
    calc trace (Kᵀ*(T*Xᵀ*N))=trace ((Kᵀ*T)*(Xᵀ*N)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Xᵀ*N)*(Kᵀ*T)) := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [retOut,hsIn_add,hsIn_smul,hsIn_smul,retForm]
  congr 2
  · rw [show T*Xᵀ*E*Y*Tᵀ=T*Xᵀ*(E*Y*Tᵀ) by simp only [Matrix.mul_assoc],move]
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · rw [show T*Xᵀ*E*Fᵀ=T*Xᵀ*(E*Fᵀ) by simp only [Matrix.mul_assoc],move]

theorem ret_form_swap (F T : Matrix ι κ ℝ) (E X Y : Matrix κ κ ℝ) :
    retForm F T E X Y=retForm F T Eᵀ Y X := by
  have z : posZ F Eᵀ=(posZ F E)ᵀ := by simp only [posZ,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have had (A B : Matrix ι ι ℝ) : Aᵀ ⊙ Bᵀ=(A ⊙ B)ᵀ := rfl
  have a : T*Yᵀ*Eᵀ*X*Tᵀ=(T*Xᵀ*E*Y*Tᵀ)ᵀ := by
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have b : F*Eᵀ*X*Tᵀ=(T*Xᵀ*E*Fᵀ)ᵀ := by
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have c : T*Yᵀ*Eᵀ*Fᵀ=(F*E*Y*Tᵀ)ᵀ := by
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  unfold retForm
  rw [z,a,b,c,had,had,hsIn_tr,had,hsIn_tr]
  congr 2
  unfold hsIn
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hadamard_apply]; ring

end one

section board
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The return pairing at time `t` in matrix form.** -/
theorem return_pair_form (U A : Matrix I I ℝ) (X Y : Matrix J J ℝ) (t : ℝ) :
    fourthTensorPair (energyR2 A X) (fourthHarmonicFlow U t (energyR2 A Y))=
      retForm (siteReadingRow A false) (siteReadingRow A true) (propMatrix192 U t) X Y := by
  set F : Matrix I J ℝ := siteReadingRow A false
  set T : Matrix I J ℝ := siteReadingRow A true
  have ent (P : Matrix I J ℝ) (Q : Matrix J I ℝ) (i j : I) :
      (P*propMatrix192 U t*Q) i j=P i ⬝ᵥ oneCoefficientFlow U t (fun d => Q d j) := by
    rw [Matrix.mul_assoc,mul_apply]
    exact sum_congr rfl fun k _ => congrArg (P i k * ·)
      (by rw [mul_apply]; exact coefficient_entry_apply U t (fun d => Q d j) k)
  have rowT (Z : Matrix J J ℝ) (i : I) (d : J) : (T*Zᵀ) i d=Z d (Sum.inr i) := by
    rw [mul_apply]
    simp only [T,transpose_apply,siteReadingRow,chartEntry,Fintype.sum_sum_type]
    simp
  have colT (i : I) : (fun d => (Y*Tᵀ) d i)=testedMomentum Y i := by
    funext d
    have := rowT Y i d
    rw [mul_apply] at this ⊢
    rw [testedMomentum,←this]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have rowF (i : I) : F i=energyPositionRow A i := position_site_row A i
  have rowX (i : I) : (T*Xᵀ) i=testedMomentum X i := funext fun d => rowT X i d
  rw [physical_fourth_return_permutations]
  simp only [retForm,hsIn,mul_sum,hadamard_apply,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [posZ,ent F Fᵀ i j,Matrix.mul_assoc (F*propMatrix192 U t) Y Tᵀ,ent F (Y*Tᵀ) i j,
    ent (T*Xᵀ) Fᵀ i j,Matrix.mul_assoc (T*Xᵀ*propMatrix192 U t) Y Tᵀ,ent (T*Xᵀ) (Y*Tᵀ) i j,
    colT,rowF,rowX]
  have q : (fun d => Fᵀ d j)=energyPositionRow A j := rowF j
  rw [q]; ring

end board

variable {Ω : Type} {l : Filter Ω} {ι κ : Ω → Type}
  [∀ u,Fintype (ι u)] [∀ u,DecidableEq (ι u)] [∀ u,Fintype (κ u)] [∀ u,DecidableEq (κ u)]
  {d : ∀ u,ι u → ℕ} {e : ∀ u,κ u → ℕ}

section null
variable {ρ σ τ : Ω → Type} [∀ u,Fintype (ρ u)] [∀ u,Fintype (σ u)] [∀ u,Fintype (τ u)]
  [∀ u,DecidableEq (ρ u)] [∀ u,DecidableEq (σ u)] [∀ u,DecidableEq (τ u)]

theorem hs_null_add {V W : ∀ u,Matrix (ρ u) (σ u) ℝ} (v : Tendsto (fun u => hsN (V u)) l (𝓝 0))
    (w : Tendsto (fun u => hsN (W u)) l (𝓝 0)) : Tendsto (fun u => hsN (V u+W u)) l (𝓝 0) :=
  squeeze_zero (fun _ => hsN_nonneg _) (fun _ => hsN_add _ _) (by simpa using v.add w)

theorem hs_null_smul {V : ∀ u,Matrix (ρ u) (σ u) ℝ} (c : ℝ) (v : Tendsto (fun u => hsN (V u)) l (𝓝 0)) :
    Tendsto (fun u => hsN (c • V u)) l (𝓝 0) := by
  simp only [hsN_smul]; simpa using v.const_mul |c|

theorem hs_null_tr {V : ∀ u,Matrix (ρ u) (σ u) ℝ} (v : Tendsto (fun u => hsN (V u)) l (𝓝 0)) :
    Tendsto (fun u => hsN (V u)ᵀ) l (𝓝 0) := by simpa only [hsN_tr] using v

theorem hs_null_left {A : ∀ u,Matrix (τ u) (ρ u) ℝ} {V : ∀ u,Matrix (ρ u) (σ u) ℝ}
    (a : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖A u‖≤C) (v : Tendsto (fun u => hsN (V u)) l (𝓝 0)) :
    Tendsto (fun u => hsN (A u*V u)) l (𝓝 0) := by
  obtain ⟨C,c,b⟩ := a
  refine squeeze_zero' (Eventually.of_forall fun _ => hsN_nonneg _) ?_ (by simpa using v.const_mul C)
  filter_upwards [b] with u b
  exact (hsN_mul_left _ _).trans (mul_le_mul_of_nonneg_right b (hsN_nonneg _))

theorem hs_null_right {A : ∀ u,Matrix (σ u) (τ u) ℝ} {V : ∀ u,Matrix (ρ u) (σ u) ℝ}
    (a : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖A u‖≤C) (v : Tendsto (fun u => hsN (V u)) l (𝓝 0)) :
    Tendsto (fun u => hsN (V u*A u)) l (𝓝 0) := by
  obtain ⟨C,c,b⟩ := a
  refine squeeze_zero' (Eventually.of_forall fun _ => hsN_nonneg _) ?_ (by simpa using v.mul_const C)
  filter_upwards [b] with u b
  exact (hsN_mul_right _ _).trans (mul_le_mul_of_nonneg_left b (hsN_nonneg _))

theorem hs_null_had {S V : ∀ u,Matrix (ρ u) (σ u) ℝ}
    (a : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖S u‖≤C) (v : Tendsto (fun u => hsN (V u)) l (𝓝 0)) :
    Tendsto (fun u => hsN (S u ⊙ V u)) l (𝓝 0) := by
  obtain ⟨C,c,b⟩ := a
  refine squeeze_zero' (Eventually.of_forall fun _ => hsN_nonneg _) ?_ (by simpa using v.const_mul C)
  filter_upwards [b] with u b
  exact (hsN_had_norm _ _).trans (mul_le_mul_of_nonneg_right b (hsN_nonneg _))

end null

/-- **Replacement of the return operator at a fixed time.** If both legs
of `Y` vanish in face bands, `retOut` changes by `o(1)` in HS norm when
the open rows and propagator are replaced by matched ones. -/
theorem ret_out_replace {F F₀ T : ∀ u,Matrix (ι u) (κ u) ℝ} {E E₀ Y : ∀ u,Matrix (κ u) (κ u) ℝ}
    (qF : Approx205 l d e F F₀) (qT : Approx205 l d e T T) (qE : Approx205 l e e E E₀)
    (y : Quiet205 l e Y) (y' : Quiet205 l e (fun u => (Y u)ᵀ)) :
    Tendsto (fun u => hsN (retOut (F u) (T u) (E u) (Y u)-retOut (F₀ u) (T u) (E₀ u) (Y u))) l (𝓝 0) := by
  have z : Approx205 l d d (fun u => posZ (F u) (E u)) (fun u => posZ (F₀ u) (E₀ u)) :=
    (qF.mul qE).mul qF.tr
  have g := (qT.tr.mul ((z.had z).had z)).mul qT
  have ef := qE.mul qF.tr
  have x1 : Tendsto (fun u => hsN ((F u*E u-F₀ u*E₀ u)*Y u*(T u)ᵀ)) l (𝓝 0) :=
    hs_null_right qT.tr.bound_left (quiet_replace (qF.mul qE) y)
  have x0 : Quiet205 l d (fun u => (F₀ u*E₀ u*Y u*(T u)ᵀ)ᵀ) := by
    have := (y'.mul_right (qF.mul qE).symm.tr.bound_left).mul_left qT
    refine (by simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using this)
  have w1 : Tendsto (fun u => hsN ((posZ (F u) (E u) ⊙ posZ (F u) (E u))ᵀ ⊙
      ((F u*E u-F₀ u*E₀ u)*Y u*(T u)ᵀ)ᵀ)) l (𝓝 0) :=
    hs_null_had (z.had z).tr.bound_left (hs_null_tr x1)
  have w2 := quiet_replace_had (z.had z).tr x0
  have w0 := x0.had (z.had z).tr.bound_right
  have c1 := hs_null_right qT.bound_left (hs_null_left ef.bound_left (hs_null_add w1 w2))
  have c2 := hs_null_right qT.bound_left (quiet_replace ef w0)
  have f1 := hs_null_right g.tr.bound_left (quiet_replace qE y)
  have f2 := hs_null_left qE.bound_right (hs_null_tr (quiet_replace g y'))
  have all := hs_null_add (hs_null_smul 24 (hs_null_add f1 f2)) (hs_null_smul 72 (hs_null_add c1 c2))
  refine all.congr fun u => congrArg hsN ?_
  have had (A B : Matrix (ι u) (ι u) ℝ) : (A ⊙ B)ᵀ=Aᵀ ⊙ Bᵀ := rfl
  have e1 (K K₀ : Matrix (κ u) (κ u) ℝ) :
      (E u-E₀ u)*Y u*Kᵀ+E₀ u*((K-K₀)*(Y u)ᵀ)ᵀ=E u*Y u*Kᵀ-E₀ u*Y u*K₀ᵀ := by
    simp only [transpose_mul,transpose_transpose,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have e2 (S S₀ X X₀ : Matrix (ι u) (ι u) ℝ) (P P₀ : Matrix (κ u) (ι u) ℝ) :
      P*(Sᵀ ⊙ (X-X₀)ᵀ+(Sᵀ-S₀ᵀ) ⊙ X₀ᵀ)*T u+(P-P₀)*(S₀ᵀ ⊙ X₀ᵀ)*T u=
        P*(S ⊙ X)ᵀ*T u-P₀*(S₀ ⊙ X₀)ᵀ*T u := by
    have : Sᵀ ⊙ (X-X₀)ᵀ+(Sᵀ-S₀ᵀ) ⊙ X₀ᵀ=(S ⊙ X)ᵀ-(S₀ ⊙ X₀)ᵀ := by
      ext i j; simp only [add_apply,sub_apply,hadamard_apply,transpose_apply]; ring
    rw [this,had S₀ X₀]
    simp only [Matrix.sub_mul,Matrix.mul_sub]; abel
  have e3 : (F u*E u-F₀ u*E₀ u)*Y u*(T u)ᵀ=F u*E u*Y u*(T u)ᵀ-F₀ u*E₀ u*Y u*(T u)ᵀ := by
    simp only [Matrix.sub_mul]
  rw [e1,e3,e2]
  unfold retOut
  module

end
end SlabHeat3D.EulerSum
