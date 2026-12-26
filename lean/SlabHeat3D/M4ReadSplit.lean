import SlabHeat3D.M4ZPol
import SlabHeat3D.M4DnSector
import SlabHeat3D.M4LevelSplit
import SlabHeat3D.M4WeakTest2

/-!
# M4: the residual of the trial polynomial, level by level

technical.tex, read-back: "On the left the first source and the full quadratic descent give
`-⟨x,D_F⟩∫χ`… All other terms are the errors bounded above." With `D_F=𝒦F-K_eF`
(`dF_paper`), the integrand of the read-back test is
`⟨x,Z_pol'+χD_F+𝒦Z_pol⟩=∑_i\mathrm{level}_i-\mathrm{rise}_{m'}-χ\,b_0 2!⟨h_0,E D_nC⟩`
(`read_integrand_eq`, from `trial_slab`). Each level splits (`level_split`) into its same-degree part
`A_i+G_i`, the artificial damping `S_i` and the descent read one grade lower `L_i`. Regrouping
(`regroup_read_levels`) pairs `L_{i+1}` with `A_i+G_i`, which is the grade read by `grade_full`, and
leaves the first row `L_0`, the top level `A_{m'}+G_{m'}`, the damping and the last rise.
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

/-- **Regrouping the levels.** -/
theorem regroup_read_levels (A S G L : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1),(A i-S i+G i+L i)=
      L 0+∑ i ∈ range N,(A i+G i+L (i+1))+(A N+G N)-∑ i ∈ range (N+1),S i := by
  have h1 : ∑ i ∈ range (N+1),(A i-S i+G i+L i)=
      ∑ i ∈ range (N+1),(A i+G i)+∑ i ∈ range (N+1),L i-∑ i ∈ range (N+1),S i := by
    rw [← sum_add_distrib,← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h1,sum_range_succ (fun i => A i+G i),sum_range_succ' L]
  simp only [sum_add_distrib]; ring

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KP" => gibbsK (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KEV" => keV (n:=n) (M:=M) one_pos zero_le_one hε hs
local notation "O" => slotObservable one_pos zero_le_one hε

/-- `⟨x,𝒦_Vy⟩=⟨x,𝒦y⟩` for `x∈V`. -/
theorem inner_kgV (m : ℕ) (x y : PS (2*(m+1))) :
    ⟪((x : PS (2*(m+1))) : H),((KG (m+1) y : PS (2*(m+1))) : H)⟫_ℝ=
      ⟪(x : H),((KP (2*(m+1)) y : PS (2*(m+1)+2)) : H)⟫_ℝ := by
  haveI := polySpace_complete (n:=n) (M:=M) one_pos zero_le_one hε (2*(m+1))
  change ⟪(x : H),(((PS (2*(m+1))).orthogonalProjection ((KP (2*(m+1)) y : PS (2*(m+1)+2)) : H) :
    PS (2*(m+1))) : H)⟫_ℝ=_
  rw [← Submodule.coe_inner,Submodule.inner_orthogonalProjection_eq_of_mem_left]

set_option maxHeartbeats 4000000 in
/-- **The read-back integrand by levels.** -/
theorem read_integrand_eq (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (hC : ∀ a b,C a b=C b a) (P : ℕ) (r : ℝ)
    (hn : 0<n) (m mm : ℕ) (hmm : mm+4 ≤ m+1)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+3 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (F : PS (2*(m+1)))
    (hDF : ((KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m) (effectiveMatrix one_pos zero_le_one hε hs) F :
        PS (2*(m+1))) : H)=
      (-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C))
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (eh : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪x,zPol' hε hs b0 Hh sc a τ z χ C P m mm r+χ r • (KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m)
        (effectiveMatrix one_pos zero_le_one hε hs) F)+KG (m+1) (zPol hε hs b0 Hh sc a τ z χ C P m mm r)⟫_ℝ=
      (∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
          (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
        riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re)) := by
  have hT := trial_slab hε hs b0 Hh sc a τ z χ C hχ hC P r hn m mm hmm rg Og Eg Qg hD
    (fun i => gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r))
    (fun i => gradeL hε hs m (i+1) (dTTr hε hs b0 Hh sc a τ z χ C P r i))
    (fun i hi => gradeL_coe hε hs (by omega) _) (fun i hi => gradeL_coe hε hs (by omega) _) x h hh eh
  rw [← hT,inner_add_right,inner_add_right,real_inner_smul_right]
  have e1 : ⟪x,zPol' hε hs b0 Hh sc a τ z χ C P m mm r⟫_ℝ=∑ i ∈ range (mm+1),
      ⟪(x : H),((gradeL hε hs m (i+1) (dTTr hε hs b0 Hh sc a τ z χ C P r i) : PS (2*(m+1))) : H)⟫_ℝ := by
    unfold zPol'; rw [inner_sum]; rfl
  have e2 : ⟪x,KG (m+1) (zPol hε hs b0 Hh sc a τ z χ C P m mm r)⟫_ℝ=∑ i ∈ range (mm+1),
      ⟪(x : H),((KP (2*(m+1)) (gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r)) :
        PS (2*(m+1)+2)) : H)⟫_ℝ := by
    unfold zPol; rw [map_sum,inner_sum]
    exact sum_congr rfl fun i _ => inner_kgV hε m x _
  have e3 : ⟪x,KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m) (effectiveMatrix one_pos zero_le_one hε hs) F⟫_ℝ=
      ⟪(x : H),(-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)⟫_ℝ := by
    rw [← hDF]; rfl
  rw [e1,e2,e3,sum_add_distrib]
  ring

end
end SlabHeat3D
