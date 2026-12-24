import SlabHeat3D.M4DirSymDt

/-!
# M4: the tensor weight `𝒮_j=S^{⊗j}` under the generator and in time

directional.tex, le:dir-transport and pr:dir-energy: with `𝒮_j=S^{⊗j}` and `𝖢_j=∑_i(B_1)_i`,
`⟨𝒮𝖢Z,Z⟩+⟨𝒮Z,𝖢Z⟩=∑_i⟨S_{≠i}\{D_BS\}_i⟩_Z` and `∂_t⟨𝒮(t)Z,Z⟩=∑_i⟨S_{≠i}\{∂_tS\}_i⟩_Z`,
the two identities that turn the one-leg `leg_transport` into the tensor statement.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_legOp (T : Fin j → Matrix J J ℝ) (A : Matrix J J ℝ) (r : Fin j) :
    (prodOp T).comp (legOp A r)=prodOp (update T r (T r*A)) := by
  rw [legOp_eq_prodOp,prodOp_comp]
  congr 1; funext h
  by_cases hh : h=r
  · subst hh; simp
  · simp [update_of_ne hh]

theorem legOp_prodOp (T : Fin j → Matrix J J ℝ) (A : Matrix J J ℝ) (r : Fin j) :
    (legOp A r).comp (prodOp T)=prodOp (update T r (A*T r)) := by
  rw [legOp_eq_prodOp,prodOp_comp]
  congr 1; funext h
  by_cases hh : h=r
  · subst hh; simp
  · simp [update_of_ne hh]

theorem prodOp_update_eq (T : Fin j → Matrix J J ℝ) (r : Fin j) (A : Matrix J J ℝ) :
    prodOp (update T r A)=(prodOp (update T r 1)).comp (legOp A r) := by
  rw [prodOp_legOp,update_self,one_mul,update_idem]

/-- **The generator on one leg with the weight**: `⟨𝒮B_rZ,Z⟩+⟨𝒮Z,B_rZ⟩=⟨S_{≠r}(B^TS_r+S_rB)_r⟩_Z`. -/
theorem drift_leg (T : Fin j → Matrix J J ℝ) (B : Matrix J J ℝ) (r : Fin j) (Z : Ten J j) :
    inner ℝ (prodOp T (legOp B r Z)) Z+inner ℝ (prodOp T Z) (legOp B r Z)=
      inner ℝ (prodOp (update T r 1) (legOp (Bᵀ*T r+T r*B) r Z)) Z := by
  have e1 : prodOp T (legOp B r Z)=prodOp (update T r 1) (legOp (T r*B) r Z) := by
    have := congrArg (fun F => F Z) (prodOp_legOp T B r)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this,prodOp_update_eq]; rfl
  have e2 : inner ℝ (prodOp T Z) (legOp B r Z)=inner ℝ (prodOp (update T r 1) (legOp (Bᵀ*T r) r Z)) Z := by
    rw [real_inner_comm,inner_legOp,real_inner_comm]
    have := congrArg (fun F => F Z) (legOp_prodOp T Bᵀ r)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this,prodOp_update_eq]; rfl
  rw [e1,e2,legOp_add,ContinuousLinearMap.add_apply,map_add,inner_add_left,add_comm]

/-- **The generator with the weight**: `⟨𝒮𝖢Z,Z⟩+⟨𝒮Z,𝖢Z⟩=∑_r⟨S_{≠r}(B^TS_r+S_rB)_r⟩_Z`. -/
theorem drift_tensor (T : Fin j → Matrix J J ℝ) (B : Matrix J J ℝ) (Z : Ten J j) :
    inner ℝ (prodOp T (cSum B Z)) Z+inner ℝ (prodOp T Z) (cSum B Z)=
      ∑ r,inner ℝ (prodOp (update T r 1) (legOp (Bᵀ*T r+T r*B) r Z)) Z := by
  simp only [cSum,ContinuousLinearMap.sum_apply,map_sum,inner_sum,sum_inner,← sum_add_distrib]
  exact sum_congr rfl fun r _ => drift_leg T B r Z

/-- **The time derivative of the tensor weight**: if `S(t)` has the entrywise derivative `S'`, then
`∂_t⟨S(t)^{⊗j}Z,Z⟩=∑_r⟨S_{≠r}(S')_r⟩_Z`. -/
theorem prodOp_deriv {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {t : ℝ} (hS : EDeriv S S' t) (Z : Ten J j) :
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => S t) Z) Z)
      (∑ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp S' r Z)) Z) t := by
  have hp : ∀ (r : Fin j) (a b : Fin j → J),∏ h,(update (fun _ => S t) r S' h) (a h) (b h)=
      (∏ h ∈ univ.erase r,S t (a h) (b h))*S' (a r) (b r) := by
    intro r a b
    rw [← mul_prod_erase _ _ (mem_univ r),update_self,mul_comm]
    congr 1
    exact prod_congr rfl fun h hh => by rw [update_of_ne (ne_of_mem_erase hh)]
  have e : ∀ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp S' r Z)) Z=
      inner ℝ (prodOp (update (fun _ => S t) r S') Z) Z := fun r => by
    rw [prodOp_update_eq (fun _ => S t) r S']; rfl
  simp only [e]
  simp only [PiLp.inner_apply,prodOp_apply,rinner]
  have d : ∀ a b : Fin j → J,HasDerivAt (fun t => ∏ h,S t (a h) (b h))
      (∑ r,(∏ h ∈ univ.erase r,S t (a h) (b h))*S' (a r) (b r)) t := by
    intro a b
    have := HasDerivAt.fun_finset_prod (u:=univ) (f:=fun h t => S t (a h) (b h)) (f':=fun h => S' (a h) (b h))
      (x:=t) fun h _ => hS (a h) (b h)
    simpa only [smul_eq_mul] using this
  have D := HasDerivAt.fun_sum (u:=univ) fun a _ => (HasDerivAt.fun_sum (u:=univ) fun b _ =>
    (d a b).mul_const (Z.ofLp b)).mul_const (Z.ofLp a)
  convert D using 1
  simp only [hp,sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem psd_of_bil {A : Matrix J J ℝ} (hA : Aᵀ=A) (h : ∀ y,0 ≤ bil A y y) : A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial,hA]
  · have := h x; rw [bil_dot] at this; simpa using this

theorem legOp_sub (A B : Matrix J J ℝ) (r : Fin j) : legOp (A-B) r=legOp A r-legOp B r := by
  rw [sub_eq_add_neg,legOp_add,← neg_one_smul ℝ B,legOp_smul,sub_eq_add_neg,neg_one_smul ℝ (legOp B r)]

/-- **le:dir-transport on tensors** (one time): if `S(t)` is symmetric and nonnegative with entrywise
derivative `S'`, and on one leg `c(B^TS+SB)-S'≤Y` as quadratic forms, then with `𝒮=S^{⊗j}`
`c(⟨𝒮𝖢Z,Z⟩+⟨𝒮Z,𝖢Z⟩)-∂_t⟨𝒮Z,Z⟩≤∑_r⟨S_{≠r}Y_r⟩_Z`. -/
theorem tensor_step {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {t : ℝ} (hS : EDeriv S S' t) (hsym : (S t)ᵀ=S t)
    (hpos : ∀ y,0 ≤ bil (S t) y y) (B Y : Matrix J J ℝ) (c : ℝ)
    (hleg : ∀ y,bil (c • (Bᵀ*S t+S t*B)-S') y y ≤ bil Y y y) (Z : Ten J j) :
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => S t) Z) Z)
      (∑ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp S' r Z)) Z) t ∧
    c*(inner ℝ (prodOp (fun _ => S t) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => S t) Z) (cSum B Z))-
      ∑ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp S' r Z)) Z ≤
      ∑ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp Y r Z)) Z := by
  refine ⟨prodOp_deriv hS Z,?_⟩
  rw [drift_tensor,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have e : c*inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp (Bᵀ*S t+S t*B) r Z)) Z-
      inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp S' r Z)) Z=
      inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp (c • (Bᵀ*S t+S t*B)-S') r Z)) Z := by
    rw [legOp_sub,legOp_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,
      inner_sub_left,real_inner_smul_left]
  rw [e]
  exact leg_lift (fun _ => S t) (fun _ => psd_of_bil hsym hpos) r _ _ (fun v => by simpa only [bil] using hleg v) Z

end SlabHeat3D
