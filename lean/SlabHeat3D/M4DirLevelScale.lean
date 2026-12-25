import SlabHeat3D.M4DirLevelConc

/-!
# M4, pr:dir-energy: the rescaled tensors as weights of the slab energy

The rise work (`rise_weighted`, le:dir-return second line) is read on the rescaled tensors
`\hat Z_i=w_iZ_i`, `w_i=\sqrt{(2i+4)!}` (`facW`), with `\hat{\mathsf R}_i=(w_{i+1}/w_i)nε\mathsf R`. The slab energy
of `dir_interval_slab` is `\sum_i⟨\mathcal S_i^{\otimes}Z_i,Z_i⟩` on the plain tensors, with a weight `\mathcal S_i`
per level. Taking `\mathcal S_i=c_iS` with `c_i^{j_i}=w_i^2` makes it the energy `\sum_i⟨S^{\otimes}\hat Z_i,\hat Z_i⟩`
of the rescaled tensors, and the rise into level `i+1` becomes `⟨S^{\otimes}\hat Z_{i+1},\hat{\mathsf R}_i\hat Z_i⟩`.

* `prodOp_const_smul`, `wLeg_scale`, `wLeg_Zsmul`: the scalings of the readings.
* `level_scale`: the one-level inequality of `level_slab` at `\hat Z_i` is the hypothesis `hmain` of
  `dir_interval_slab` at level `i` for the weight `c_iS`; the shift `s_i\ge0` is dissipative.
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor EulerSum Function
noncomputable section

section
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_const_smul (c : ℝ) (S : Matrix J J ℝ) :
    prodOp (fun _ : Fin j => c • S)=c^j • prodOp (fun _ : Fin j => S) := by
  rw [prodOp_smul (fun _ => c) (fun _ => S),prod_const,card_univ,Fintype.card_fin]

theorem wLeg_scale (c : ℝ) (S S' : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    wLeg (c • S) h (c • S') Z=c^j*wLeg S h S' Z := by
  have e : update (fun _ => c • S) h (1 : Matrix J J ℝ)=fun k => update (fun _ => c) h (1:ℝ) k •
      update (fun _ => S) h 1 k := by
    funext k
    by_cases hk : k=h
    · subst hk; simp
    · simp [update_of_ne hk]
  have hj : j=(j-1)+1 := by have := h.2; omega
  unfold wLeg
  rw [e,prodOp_smul,prod_update_const,legOp_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,real_inner_smul_left,real_inner_smul_left]
  have hp : c^j=c^(j-1)*c := by rw [← pow_succ,← hj]
  rw [hp]; ring

theorem wLeg_Zsmul (w : ℝ) (S X : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    wLeg S h X (w • Z)=w^2*wLeg S h X Z := by
  unfold wLeg
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]; ring

omit [DecidableEq J] in
theorem inner_Zsmul (T : Ten J j →L[ℝ] Ten J j) (X : Ten J j →L[ℝ] Ten J j) (w : ℝ) (Z : Ten J j) :
    inner ℝ (T (w • Z)) (X (w • Z))=w^2*inner ℝ (T Z) (X Z) := by
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]; ring
end

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The one-level inequality on the rescaled tensor as `hmain`.** If the energy of level `i` holds
at `\hat Z=wZ` for the weight `W` (the form of `level_slab`), then it holds at `Z` for the weight `cW` with
`c^{j}=w^2`, with generator `slabA` (the shift `s_i\ge0` only helps) and insertion `slabPc`. -/
theorem level_scale {V0 : Matrix (Site n M) (Site n M) ℝ} (sc : ℕ → ℝ) (Hh b0 : ℝ)
    {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (i : ℕ) (W W' : Matrix J J ℝ)
    (Z : Ten J (2*i+4)) {c w Rise Rem ξ : ℝ} (hcw : c^(2*i+4)=w^2) (hsc : 0 ≤ sc i) (hW : W.PosSemidef)
    (hL : -∑ h,wLeg W h W' (w • Z)+2*inner ℝ (prodOp (fun _ => W) (w • Z)) ((n:ℝ) • cSum (energyDriftMatrix V0)ᵀ (w • Z))+
        2*b0*inner ℝ (prodOp (fun _ => W) (w • Z)) (grP V0 Hh a τ z (2*i+4) (w • Z))+2*Rise ≤
      -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => W) (w • Z)) (w • Z)+Rem) :
    -∑ h,wLeg (c • W) h (c • W') Z+(2*inner ℝ (prodOp (fun _ => c • W) Z) (slabA V0 sc i Z)+
        2*b0*inner ℝ (prodOp (fun _ => c • W) Z) (slabPc V0 Hh a τ z i Z))+2*Rise ≤
      -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => c • W) Z) Z)+Rem := by
  have hN : 0 ≤ inner ℝ (prodOp (fun _ => W) Z) Z := prodOp_psd (fun _ => hW) Z
  have e1 : ∑ h,wLeg W h W' (w • Z)=w^2*∑ h,wLeg W h W' Z := by
    rw [mul_sum]; exact sum_congr rfl fun h _ => wLeg_Zsmul w W W' h Z
  have e2 : inner ℝ (prodOp (fun _ => W) (w • Z)) ((n:ℝ) • cSum (energyDriftMatrix V0)ᵀ (w • Z))=
      w^2*inner ℝ (prodOp (fun _ => W) Z) ((n:ℝ) • cSum (energyDriftMatrix V0)ᵀ Z) := by
    have := inner_Zsmul (prodOp (fun _ => W)) ((n:ℝ) • cSum (j:=2*i+4) (energyDriftMatrix V0)ᵀ) w Z
    simpa only [ContinuousLinearMap.smul_apply] using this
  have e3 : inner ℝ (prodOp (fun _ => W) (w • Z)) (grP V0 Hh a τ z (2*i+4) (w • Z))=
      w^2*inner ℝ (prodOp (fun _ => W) Z) (grP V0 Hh a τ z (2*i+4) Z) :=
    inner_Zsmul (prodOp (fun _ => W)) (grP V0 Hh a τ z (2*i+4)) w Z
  have e4 : inner ℝ (prodOp (fun _ => W) (w • Z)) (w • Z)=w^2*inner ℝ (prodOp (fun _ => W) Z) Z := by
    have := inner_Zsmul (prodOp (fun _ => W)) (1 : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)) w Z
    simpa only [ContinuousLinearMap.one_apply] using this
  rw [e1,e2,e3,e4,← hcw] at hL
  have f1 : ∑ h,wLeg (c • W) h (c • W') Z=c^(2*i+4)*∑ h,wLeg W h W' Z := by
    rw [mul_sum]; exact sum_congr rfl fun h _ => wLeg_scale c W W' h Z
  rw [f1,prodOp_const_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    slabA_apply,inner_sub_right,real_inner_smul_right _ Z,slabPc]
  have hq : 0 ≤ c^(2*i+4) := by rw [hcw]; exact sq_nonneg w
  have hd : 0 ≤ c^(2*i+4)*(sc i*inner ℝ (prodOp (fun _ => W) Z) Z) := mul_nonneg hq (mul_nonneg hsc hN)
  have e : ((n:ℝ) • cSum (energyDriftMatrix V0)ᵀ Z)=(n:ℝ) • cSum (energyDriftMatrix V0)ᵀ Z := rfl
  push_cast at hL ⊢
  nlinarith [hL,hd]

end
end SlabHeat3D
