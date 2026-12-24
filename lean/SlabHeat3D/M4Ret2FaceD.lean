import SlabHeat3D.M4Ret2Face
import SlabHeat3D.M4Locality

/-!
# M4, le:dir-return second line: the face-sandwiched factor decays in the face distance

For `H_b=∑_lc_l\mathrm{faceHM}_l` the factor of `ker_face` is `X=r_{U^{-1}}(B^k)^T` against
`Γ=\mathrm{diag}(0,\mathrm{friction})`. The weighted row sums of `B` are bounded uniformly
(`drift_row`, the computation of `flow_locality`), so `|(B^k)_{ae}|≤κ^ke^{-μd(a,e)}`; with the row decay
of `U^{-1}` (`roots_decay215`) the product decays at rate `min(t,μ)/2` (`rowB_decay`), and on the faces
the slab distance dominates the face distance (`face_steps`), which is the input of `face_w`
(`face_X`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coordDist_nonneg' {n M : ℕ} (a b : SlabCoord (Site n M)) : 0 ≤ coordDist a b := by
  unfold coordDist slabDistance; exact Nat.cast_nonneg _

/-- **Weighted row sums of the drift**, uniformly in `n,M,ε`. -/
theorem drift_row {ν : ℝ} (hν : 0<ν) :
    ∃ κ μ : ℝ,0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      (a : SlabCoord (Site n M)),
      ∑ e,|((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ) a e| * Real.exp (μ*coordDist a e) ≤ κ := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set S := 2*(2*(1+1/(t/2)))^3
  refine ⟨L*S+2,t/2,by positivity,by positivity,?_⟩
  intro n M _ ε hε hs a
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A := (energyDriftMatrix U)ᵀ
  have hent : ∀ a e : SlabCoord (Site n M),|A a e| ≤ L*Real.exp (-t*coordDist a e)+(if a=e then 2 else 0) := by
    intro a e
    have hU : ∀ i k : Site n M,|U i k| ≤ L*Real.exp (-t*slabDistance i k) := fun i k => (hdec n M hε hs i k).1
    have hsym : ∀ i k : Site n M,slabDistance i k=slabDistance k i := fun i k => by
      unfold slabDistance; rw [slab_steps_symm]
    cases a with
    | inl i => cases e with
      | inl k => simp [A,energyDriftMatrix,transpose_apply]; positivity
      | inr k =>
        simp only [A,energyDriftMatrix,transpose_apply,fromBlocks_apply₂₁,neg_apply,abs_neg,coordDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id,reduceCtorEq,if_false,add_zero]
        rw [hsym]; exact hU k i
    | inr i => cases e with
      | inl k =>
        simp only [A,energyDriftMatrix,transpose_apply,fromBlocks_apply₁₂,coordDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id,reduceCtorEq,if_false,add_zero]
        rw [hsym]; exact hU k i
      | inr k =>
        have hA : A (Sum.inr i) (Sum.inr k)=-(diagonal (friction (n:=n) (M:=M))) k i := rfl
        have h0 : 0 ≤ L*Real.exp (-t*coordDist (Sum.inr i : SlabCoord (Site n M)) (Sum.inr k)) := by positivity
        rw [hA]
        by_cases h : i=k
        · subst h
          simp only [neg_apply,diagonal_apply_eq,abs_neg,if_true]
          rw [abs_of_nonneg (friction_le_two _).1]
          linarith [(friction_le_two (n:=n) (M:=M) i).2]
        · have hne : (Sum.inr i : SlabCoord (Site n M)) ≠ Sum.inr k := fun e => h (Sum.inr_injective e)
          rw [diagonal_apply_ne _ (Ne.symm h),if_neg hne]
          simpa using h0
  calc ∑ e,abs (A a e)*Real.exp (t/2*coordDist a e)
      ≤ ∑ e,(L*Real.exp (-(t/2)*coordDist a e)+(if a=e then 2 else 0)) := by
        refine sum_le_sum fun e _ => ?_
        refine (mul_le_mul_of_nonneg_right (hent a e) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [add_mul,mul_assoc,← Real.exp_add]
        congr 1
        · congr 2; ring
        · split_ifs with h
          · subst h; simp [coordDist_self]
          · simp
    _ = L*∑ e,Real.exp (-(t/2)*coordDist a e)+2 := by
        rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ L*S+2 := by
        have := mul_le_mul_of_nonneg_left (coord_exponential_sum (n:=n) (M:=M) a (show 0<t/2 by positivity)) hL.le
        simp only [S]; linarith

/-- On a face site the slab distance dominates the face distance. -/
theorem face_steps {n M : ℕ} [NeZero M] {i : Site n M} (hi : friction i ≠ 0) (x : Site n M) :
    faceDist x i ≤ slabSteps x i := by
  have hf : i.1=0 ∨ i.1=Fin.last n := by
    by_contra hc; push Not at hc; apply hi; simp [friction,hc.1,hc.2]
  have hx := x.1.isLt
  unfold faceDist faceDepth slabSteps trd
  rcases hf with hf|hf
  · rw [hf]; simp only [Fin.val_zero]; omega
  · rw [hf]; simp only [Fin.val_last]; omega

/-- **The product `r_{U^{-1}}(B^k)^T` decays** at rate `min(t,μ)/2`, uniformly in `n,M,ε`. -/
theorem rowB_decay {ν : ℝ} (hν : 0<ν) :
    ∃ mr Cx κ : ℝ,0 < mr ∧ 0 ≤ Cx ∧ 0 ≤ κ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      (k : ℕ) (x : Site n M) (f : SlabCoord (Site n M)),
      |(rowsF (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹*
        (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^k)ᵀ) x f| ≤
        Cx*κ^k*Real.exp (-(mr*coordDist (Sum.inl x) f)) := by
  obtain ⟨κ,μ,hκ,hμ,hB⟩ := drift_row hν
  obtain ⟨t0,ht0,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set Cs := 2*(2*(1+1/(t0/2)))^3
  set mr := min t0 μ/2
  have hm : 0 < mr := by positivity
  have hm1 : mr ≤ t0/2 := by have := min_le_left t0 μ; simp only [mr]; linarith
  have hm2 : mr ≤ μ := by have := min_le_right t0 μ; simp only [mr]; linarith
  refine ⟨mr,L*Cs,κ,hm,by positivity,hκ,?_⟩
  intro n M _ ε hε hs k x f
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set B := (energyDriftMatrix U)ᵀ
  have hrow : ∀ b,|energyPositionRow U⁻¹ x b| ≤ L*Real.exp (-(t0*coordDist (.inl x) b)) := by
    intro b
    rcases b with b|b
    · have := (hdec n M hε hs x b).2
      simpa [energyPositionRow,coordDist,coordSite,neg_mul] using this
    · simp [energyPositionRow]; positivity
  have hpow : ∀ a e,|(B^k) a e| ≤ κ^k*Real.exp (-(μ*coordDist a e)) := fun a e =>
    pow_entry_le coordDist coordDist_self coordDist_tri hμ.le B hκ (hB n M hε hs) k a e
  have e : (rowsF U⁻¹*(B^k)ᵀ) x f=∑ b,energyPositionRow U⁻¹ x b*(B^k) f b := by
    simp only [mul_apply,transpose_apply,rowsF]
  rw [e]
  have term : ∀ b,|energyPositionRow U⁻¹ x b*(B^k) f b| ≤
      L*κ^k*Real.exp (-(mr*coordDist (Sum.inl x) f))*Real.exp (-(t0/2)*coordDist (Sum.inl x) b) := by
    intro b
    rw [abs_mul]
    have d1 := coordDist_nonneg' (Sum.inl x : SlabCoord (Site n M)) b
    have d2 := coordDist_nonneg' f b
    have tri : coordDist (Sum.inl x) f ≤ coordDist (Sum.inl x) b+coordDist f b := by
      rw [coordDist_symm' f b]; exact coordDist_tri _ _ _
    have ex : Real.exp (-(t0*coordDist (.inl x) b))*Real.exp (-(μ*coordDist f b)) ≤
        Real.exp (-(mr*coordDist (Sum.inl x) f))*Real.exp (-(t0/2)*coordDist (Sum.inl x) b) := by
      rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left tri hm.le,mul_le_mul_of_nonneg_right hm1 d1,
        mul_le_mul_of_nonneg_right hm2 d2]
    calc _ ≤ (L*Real.exp (-(t0*coordDist (.inl x) b)))*(κ^k*Real.exp (-(μ*coordDist f b))) :=
          mul_le_mul (hrow b) (hpow f b) (abs_nonneg _) (by positivity)
      _=L*κ^k*(Real.exp (-(t0*coordDist (.inl x) b))*Real.exp (-(μ*coordDist f b))) := by ring
      _ ≤ L*κ^k*(Real.exp (-(mr*coordDist (Sum.inl x) f))*Real.exp (-(t0/2)*coordDist (Sum.inl x) b)) :=
          mul_le_mul_of_nonneg_left ex (by positivity)
      _=_ := by ring
  have hsum := coord_exponential_sum (n:=n) (M:=M) (Sum.inl x) (show 0<t0/2 by positivity)
  calc _ ≤ ∑ b,|energyPositionRow U⁻¹ x b*(B^k) f b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b,L*κ^k*Real.exp (-(mr*coordDist (Sum.inl x) f))*Real.exp (-(t0/2)*coordDist (Sum.inl x) b) :=
        sum_le_sum fun b _ => term b
    _=L*κ^k*Real.exp (-(mr*coordDist (Sum.inl x) f))*∑ b,Real.exp (-(t0/2)*coordDist (Sum.inl x) b) := by
        rw [mul_sum]
    _ ≤ L*κ^k*Real.exp (-(mr*coordDist (Sum.inl x) f))*Cs := mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_ := by ring

/-- **The input of `face_w`** for `X=r_{U^{-1}}(B^k)^T` and `Γ=\mathrm{diag}(0,\mathrm{friction})`. -/
theorem face_X {n M : ℕ} [NeZero M] {X : Matrix (Site n M) (SlabCoord (Site n M)) ℝ} {Lx mr : ℝ} (hm : 0 ≤ mr) (hLx : 0 ≤ Lx)
    (hX : ∀ x f,|X x f| ≤ Lx*Real.exp (-(mr*coordDist (Sum.inl x) f))) (x : Site n M) (f : SlabCoord (Site n M)) :
    |Sum.elim (0 : Site n M → ℝ) (friction (n:=n) (M:=M)) f*X x f| ≤ (2*Lx)*Real.exp (-mr*faceDist x (jSite f)) := by
  rcases f with i|i
  · simp; positivity
  · simp only [Sum.elim_inr,jSite,id]
    by_cases hi : friction i=0
    · rw [hi,zero_mul,abs_zero]; positivity
    · rw [abs_mul,abs_of_nonneg (friction_le_two i).1]
      have h1 := hX x (Sum.inr i)
      have hd : (faceDist x i : ℝ) ≤ coordDist (Sum.inl x) (Sum.inr i) := by
        simp only [coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id,slabDistance]
        exact_mod_cast face_steps hi x
      have h2 : Real.exp (-(mr*coordDist (Sum.inl x) (Sum.inr i))) ≤ Real.exp (-mr*faceDist x i) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc _ ≤ 2*(Lx*Real.exp (-(mr*coordDist (Sum.inl x) (Sum.inr i)))) :=
            mul_le_mul (friction_le_two i).2 h1 (abs_nonneg _) (by norm_num)
        _ ≤ 2*(Lx*Real.exp (-mr*faceDist x i)) := by gcongr
        _=_ := by ring

end
end SlabHeat3D
