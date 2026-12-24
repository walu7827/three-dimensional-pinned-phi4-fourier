import SlabHeat3D.M4DirTransT

/-!
# M4: the potential tail in face weights

directional.tex, le:dir-transport: "The tail `v_l` of the self-consistent potential costs
`C^jnε‖(D_κ)_iZ‖²` per leg". In `leg_transport` the tail is read on the energy coordinates
`(Uz,p)`; here it is moved back to `y=(z,p)`: `U=Ω+(U_0-Ω)+(U-U_0)` with `Ω` exponentially local, `U_0-Ω`
local at the faces and `‖U-U_0‖≤rootShiftC ν ε=O(ε)`, so
`∑e^{-αd}((Uz)^2+p^2)≤K∑e^{-σd}y^2+3\,rootShiftC^2‖y‖^2`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section


theorem sq_three (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

/-- **The potential tail in face weights**, one leg. -/
theorem tail_dmv {ν : ℝ} (hν : 0<ν) {α : ℝ} (hα : 0<α) :
    ∃ σ>0,∃ K ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (y : SlabCoord (Site n M) → ℝ),
      wsum (endWeight α) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y) ≤
        K*wsum (faceWt σ) y+3*rootShiftC ν ε^2*wsum (fun _ => 1) y := by
  obtain ⟨t,s,Q,Qi,AU,K1,KF,ht,hts,hQ,hQi,h11,h1F,hb⟩ := bare_consts hν
  obtain ⟨sf,hsf,Lf,hLf,hX⟩ := face_root_exp hν
  have hs0 : 0<s := lt_of_lt_of_le ht hts
  obtain ⟨t',ht'd⟩ : ∃ x : ℝ,x=min s (min (2*α) sf) := ⟨_,rfl⟩
  have ht'0 : 0<t' := by rw [ht'd]; exact lt_min hs0 (lt_min (by linarith) hsf)
  have ht's : t' ≤ s := by rw [ht'd]; exact min_le_left _ _
  have ht'a : t'/2 ≤ α := by
    have : t' ≤ 2*α := by rw [ht'd]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ht'f : t'/2 ≤ sf := by
    have : t' ≤ sf := by rw [ht'd]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨κ,hκd⟩ : ∃ x : ℝ,x=Lf*faceC sf := ⟨_,rfl⟩
  have hκ : 0 ≤ κ := by rw [hκd]; exact mul_nonneg hLf.le (faceC_pos hsf).le
  refine ⟨t'/2,by linarith,3*mvC Q s t'+3*(κ*κ)+1,by have := one_le_mvC Q s t'; positivity,?_⟩
  intro n M _ ε hε hs y
  obtain ⟨-,hUs,-,-,-,-⟩ := hb n M 0
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs with hUd
  set W := bareRoot ν n M
  set X := freeRoot n M hν-W
  set D := U-freeRoot n M hν
  have hsplit : U=W+X+D := by simp only [X,D,W]; abel
  set z : (Site n M) → ℝ := y ∘ Sum.inl
  set p : (Site n M) → ℝ := y ∘ Sum.inr
  have hρ : ∀ l : (Site n M),0 ≤ faceWt (t'/2) l := faceWt_nonneg _
  have hρ1 : ∀ l : (Site n M),faceWt (t'/2) l ≤ 1 := fun l => Real.exp_le_one_iff.mpr (by
    have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
    nlinarith)
  have hend : ∀ l : (Site n M),endWeight α l ≤ faceWt (t'/2) l := fun l => by
    unfold endWeight faceWt
    have e : (endDepth l.1:ℝ)=faceDepth l := rfl
    rw [e]
    have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heW : ∀ l : (Site n M),eW t' 0 1 l=faceWt (t'/2) l := fun l => by
    unfold eW faceWt; rw [zero_add,one_mul]; rfl
  -- the three pieces of `Uz`
  have a1 : ∑ l,faceWt (t'/2) l*(∑ u,W l u*z u)^2 ≤ mvC Q s t'*∑ l,faceWt (t'/2) l*z l^2 := by
    have := move_vec W hQ ht'0 ht's hUs le_rfl zero_le_one z
    simpa only [heW] using this
  have a2 : ∑ l,faceWt (t'/2) l*(∑ u,X l u*z u)^2 ≤ κ*κ*∑ l,faceWt (t'/2) l*z l^2 := by
    refine weight_conj X (faceWt (t'/2)) hρ (fun l => ?_) (fun u => ?_) z
    · calc ∑ u,(abs (X l u)) ≤ ∑ u,Lf*Real.exp (-sf*faceDist l u) := sum_le_sum fun u _ => hX n M l u
        _=Lf*∑ u,Real.exp (-sf*faceDist l u) := by rw [mul_sum]
        _ ≤ Lf*(Real.exp (-sf*faceDepth l)*faceC sf) := mul_le_mul_of_nonneg_left (face_row hsf l) hLf.le
        _ ≤ κ := by
          rw [hκd]
          have : Real.exp (-sf*faceDepth l) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
            nlinarith)
          have := faceC_pos hsf
          nlinarith
    · calc ∑ l,faceWt (t'/2) l*(abs (X l u)) ≤ ∑ l,(abs (X l u)) :=
            sum_le_sum fun l _ => by have := hρ1 l; have := abs_nonneg (X l u); nlinarith
        _ ≤ ∑ l,Lf*Real.exp (-sf*faceDist l u) := sum_le_sum fun l _ => hX n M l u
        _=Lf*∑ l,Real.exp (-sf*faceDist l u) := by rw [mul_sum]
        _ ≤ Lf*(Real.exp (-sf*faceDepth u)*faceC sf) := mul_le_mul_of_nonneg_left (face_col hsf u) hLf.le
        _ ≤ κ*faceWt (t'/2) u := by
          rw [hκd]
          have : Real.exp (-sf*faceDepth u) ≤ faceWt (t'/2) u := by
            unfold faceWt
            have : (0:ℝ) ≤ faceDepth u := Nat.cast_nonneg _
            exact Real.exp_le_exp.mpr (by nlinarith)
          have := faceC_pos hsf
          nlinarith
  have a3 : ∑ l,faceWt (t'/2) l*(∑ u,D l u*z u)^2 ≤ rootShiftC ν ε^2*∑ l,z l^2 := by
    have h1 : ∑ l,faceWt (t'/2) l*(∑ u,D l u*z u)^2 ≤ ∑ l,(D *ᵥ z) l^2 :=
      sum_le_sum fun l _ => by
        have := hρ1 l; have := sq_nonneg (∑ u,D l u*z u)
        simp only [mulVec,dotProduct]; nlinarith
    have h2 := mulVec_sq_le D z
    have hD : ‖D‖ ≤ rootShiftC ν ε := hroot_diff_norm hν hε hs
    have h3 : ‖D‖^2 ≤ rootShiftC ν ε^2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
    have h4 : 0 ≤ ∑ l,z l^2 := sum_nonneg fun l _ => sq_nonneg _
    nlinarith
  -- assemble
  have hUz : ∀ l,(∑ u,U l u*z u)=(∑ u,W l u*z u)+(∑ u,X l u*z u)+(∑ u,D l u*z u) := by
    intro l; rw [hsplit]; simp only [add_apply,add_mul,sum_add_distrib]
  unfold wsum
  simp only [dmv_inl,dmv_inr]
  have hz : ∑ l,endWeight α l*(∑ u,U l u*y (Sum.inl u))^2 ≤
      3*(mvC Q s t'*∑ l,faceWt (t'/2) l*z l^2+κ*κ*∑ l,faceWt (t'/2) l*z l^2+rootShiftC ν ε^2*∑ l,z l^2) := by
    calc ∑ l,endWeight α l*(∑ u,U l u*y (Sum.inl u))^2 ≤ ∑ l,faceWt (t'/2) l*(∑ u,U l u*z u)^2 :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hend l) (sq_nonneg _)
      _ ≤ ∑ l,faceWt (t'/2) l*(3*((∑ u,W l u*z u)^2+(∑ u,X l u*z u)^2+(∑ u,D l u*z u)^2)) :=
          sum_le_sum fun l _ => by rw [hUz]; exact mul_le_mul_of_nonneg_left (sq_three _ _ _) (hρ l)
      _=3*(∑ l,faceWt (t'/2) l*(∑ u,W l u*z u)^2+∑ l,faceWt (t'/2) l*(∑ u,X l u*z u)^2+
          ∑ l,faceWt (t'/2) l*(∑ u,D l u*z u)^2) := by
          rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
          exact sum_congr rfl fun l _ => by ring
      _ ≤ _ := by linarith
  have hp : ∑ l,endWeight α l*y (Sum.inr l)^2 ≤ ∑ l,faceWt (t'/2) l*p l^2 :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hend l) (sq_nonneg _)
  have z0 : 0 ≤ ∑ l,faceWt (t'/2) l*z l^2 := sum_nonneg fun l _ => mul_nonneg (hρ l) (sq_nonneg _)
  have p0 : 0 ≤ ∑ l,faceWt (t'/2) l*p l^2 := sum_nonneg fun l _ => mul_nonneg (hρ l) (sq_nonneg _)
  have q0 : 0 ≤ ∑ l : (Site n M),(fun _ => (1:ℝ)) l*p l^2 := sum_nonneg fun l _ => by positivity
  have hm := one_le_mvC Q s t'
  have hzz : ∑ l : (Site n M),(fun _ => (1:ℝ)) l*y (Sum.inl l)^2=∑ l,z l^2 := sum_congr rfl fun l _ => one_mul _
  rw [hzz]
  have r0 : 0 ≤ rootShiftC ν ε^2 := sq_nonneg _
  change _ ≤ (3*mvC Q s t'+3*(κ*κ)+1)*(∑ l,faceWt (t'/2) l*z l^2+∑ l,faceWt (t'/2) l*p l^2)+
    3*rootShiftC ν ε^2*(∑ l,z l^2+∑ l : (Site n M),(fun _ => (1:ℝ)) l*p l^2)
  nlinarith

end
end SlabHeat3D
