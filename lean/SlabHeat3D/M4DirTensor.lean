import SlabHeat3D.M4DirRead

/-!
# The weight on the other legs (directional.tex, le:dir-transport)

`S_{≠i}=∏_{h≠i}S_h` as a tensor-product operator, and the lifting of a one-leg quadratic-form
inequality to `⟨S_{≠i}X_i⟩_Z≤⟨S_{≠i}Y_i⟩_Z`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] {j : ℕ}

/-- **A positive semidefinite real matrix is `TᵀT`** (spectral theorem). -/
theorem psd_factor {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} (hA : A.PosSemidef) :
    ∃ T : Matrix X X ℝ,A=Tᵀ*T := by
  have hs := hA.1.spectral_theorem
  set U : Matrix X X ℝ := (hA.1.eigenvectorUnitary : Matrix X X ℝ)
  refine ⟨diagonal (fun i => Real.sqrt (hA.1.eigenvalues i))*Uᵀ,?_⟩
  rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,
    transpose_transpose]
  have e : ∀ i,Real.sqrt (hA.1.eigenvalues i)*Real.sqrt (hA.1.eigenvalues i)=hA.1.eigenvalues i :=
    fun i => Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  simp only [e]
  conv_lhs => rw [hs]
  rw [Unitary.conjStarAlgAut_apply]
  simp [U,Matrix.mul_assoc,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]

/-- The tensor-product operator `⊗_hT_h`. -/
noncomputable def prodOp (T : Fin j → Matrix J J ℝ) : Ten J j →L[ℝ] Ten J j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => WithLp.toLp 2 fun a => ∑ b,(∏ h,T h (a h) (b h))*K.ofLp b
      map_add' := fun K L => by
        ext a; simp [mul_add,sum_add_distrib]
      map_smul' := fun c K => by
        ext a; simp [mul_sum]; exact sum_congr rfl fun s _ => by ring }

@[simp] theorem prodOp_apply (T : Fin j → Matrix J J ℝ) (K : Ten J j) (a : Fin j → J) :
    (prodOp T K).ofLp a=∑ b,(∏ h,T h (a h) (b h))*K.ofLp b := rfl

theorem prodOp_comp (T T' : Fin j → Matrix J J ℝ) :
    (prodOp T).comp (prodOp T')=prodOp (fun h => T h*T' h) := by
  ext K a
  simp only [ContinuousLinearMap.comp_apply,prodOp_apply,Matrix.mul_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have := Finset.prod_univ_sum (fun _ : Fin j => (univ : Finset J)) (fun h x => T h (a h) x*T' h x (c h))
  rw [Fintype.piFinset_univ] at this
  rw [this,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib]; ring

theorem inner_prodOp (T : Fin j → Matrix J J ℝ) (K L : Ten J j) :
    inner ℝ (prodOp T K) L=inner ℝ K (prodOp (fun h => (T h)ᵀ) L) := by
  simp only [PiLp.inner_apply,prodOp_apply,rinner,transpose_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **A one-leg operator is a tensor-product operator.** -/
theorem legOp_eq_prodOp [DecidableEq J] (A : Matrix J J ℝ) (r : Fin j) :
    legOp A r=prodOp (update (fun _ => (1 : Matrix J J ℝ)) r A) := by
  ext K a
  simp only [legOp_apply,prodOp_apply]
  have hp : ∀ b : Fin j → J,∏ h,(update (fun _ => (1 : Matrix J J ℝ)) r A h) (a h) (b h)=
      A (a r) (b r)*∏ h ∈ univ.erase r,(1 : Matrix J J ℝ) (a h) (b h) := by
    intro b
    rw [← Finset.mul_prod_erase _ _ (mem_univ r),update_self]
    congr 1
    refine prod_congr rfl fun h hh => ?_
    rw [update_of_ne (ne_of_mem_erase hh)]
  simp only [hp]
  have hb : ∀ s,A (a r) s*K.ofLp (update a r s)=
      ∑ b : Fin j → J,if b=update a r s then A (a r) (b r)*K.ofLp b else 0 := by
    intro s; rw [sum_ite_eq']; simp
  simp only [hb]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hc : ∀ h ∈ univ.erase r,a h=b h
  · rw [prod_eq_one (fun h hh => by rw [one_apply,if_pos (hc h hh)]),mul_one]
    rw [Finset.sum_eq_single (b r)]
    · rw [if_pos]
      · ext h
        by_cases hh : h=r
        · subst hh; simp
        · rw [update_of_ne hh]; exact (hc h (mem_erase.mpr ⟨hh,mem_univ _⟩)).symm
    · intro s _ hs
      rw [if_neg]
      intro e; apply hs; rw [e]; simp
    · simp
  · push Not at hc
    obtain ⟨h,hh,hne⟩ := hc
    rw [prod_eq_zero hh (by rw [one_apply,if_neg hne]),mul_zero,zero_mul]
    refine sum_eq_zero fun s _ => ?_
    rw [if_neg]
    intro e; apply hne
    rw [e,update_of_ne (ne_of_mem_erase hh)]

/-- `S_{≠r}` commutes with operators on leg `r`. -/
theorem prodOp_comm_leg [DecidableEq J] (T : Fin j → Matrix J J ℝ) (r : Fin j) (hT : T r=1) (A : Matrix J J ℝ) :
    (prodOp T).comp (legOp A r)=(legOp A r).comp (prodOp T) := by
  rw [legOp_eq_prodOp,prodOp_comp,prodOp_comp]
  congr 1
  funext h
  by_cases hh : h=r
  · subst hh; rw [hT,update_self]; simp
  · rw [update_of_ne hh]; simp

/-- **The one-leg inequality lifts with the weight on the other legs** (le:dir-transport,
"carrying `S_{\ne i}` on the other legs"): if `vᵀXv≤vᵀYv` for all `v` and the `S_h` are positive
semidefinite, then `⟨S_{≠r}X_r⟩_Z≤⟨S_{≠r}Y_r⟩_Z`. -/
theorem leg_lift [DecidableEq J] (S : Fin j → Matrix J J ℝ) (hS : ∀ h,(S h).PosSemidef) (r : Fin j) (X Y : Matrix J J ℝ)
    (hXY : ∀ v : J → ℝ,bil X v v ≤ bil Y v v) (Z : Ten J j) :
    inner ℝ (prodOp (update S r 1) (legOp X r Z)) Z ≤ inner ℝ (prodOp (update S r 1) (legOp Y r Z)) Z := by
  choose T hT using fun h => psd_factor (hS h)
  set T' := update T r 1
  have hS' : update S r 1=fun h => (T' h)ᵀ*T' h := by
    funext h
    by_cases hh : h=r
    · subst hh; simp [T']
    · simp only [T',update_of_ne hh]; exact hT h
  have key : ∀ W : Matrix J J ℝ,inner ℝ (prodOp (update S r 1) (legOp W r Z)) Z=
      inner ℝ (legOp W r (prodOp T' Z)) (prodOp T' Z) := by
    intro W
    rw [hS',← prodOp_comp (fun h => (T' h)ᵀ) T',ContinuousLinearMap.comp_apply]
    have hc := congrArg (fun F => F Z) (prodOp_comm_leg T' r (by simp [T']) W)
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [inner_prodOp]
    simp only [transpose_transpose]
    rw [hc]
  rw [key,key,inner_legOp_fibre,inner_legOp_fibre]
  exact sum_le_sum fun ρ _ => by simpa only [bil] using hXY (fibre r (prodOp T' Z) ρ)

end SlabHeat3D
