import SlabHeat3D.M4GradeDesc
import SlabHeat3D.M4GrLocK

/-!
# M4: a test grade reduced to `𝒫-B_{\rm loc}`

growing.tex, le:gr-identities and le:gr-loc: at the test grade of level `i-1` the insertion
`b_0𝒫`, the static part `-6b_0K_q` of the fourth line and the descent `b_0T_{\rm ret}` of level `i`
combine to `b_0(j-2)!\,φ(𝒫Z-(B_{\rm loc})_{[j]}Z)` with `B_{\rm loc}=6K_q-T_{\rm ret}` cut at `T`
(`tret_eq`, `grade_combine`). What is left is the last insertion, the selected-drift and the two-leg
readings, and the errors of `grade_same` and `grade_desc`.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **The cut return of `desc_rec_all` is `6K_q-B_{\rm loc}`.** -/
theorem tret_eq (U : Matrix I I ℝ) {T : ℝ} (hT : 0 ≤ T) {j : ℕ} (Z : Ten J j) :
    (∫ t in (0)..T,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten J j →L[ℝ] Ten J j))) Z=
      cSum (j:=j) ((6:ℝ) • kernel197 U 0 false) Z-cSum (j:=j) (Bloc U T) Z := by
  set L : Matrix J J ℝ →L[ℝ] (Ten J j →L[ℝ] Ten J j) := LinearMap.toContinuousLinearMap (cSumLin : Matrix J J ℝ →ₗ[ℝ] (Ten J j →L[ℝ] Ten J j))
  have hL : ∀ X,L X=cSum (j:=j) X := fun X => rfl
  have hr : Continuous (returnMatrix203 U) := return_cont203 U
  have e1 : (∫ t in (0)..T,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten J j →L[ℝ] Ten J j)))=
      L ((6:ℝ) • ∫ t in (0)..T,returnMatrix203 U t) := by
    rw [map_smul,← L.intervalIntegral_comp_comm (hr.intervalIntegrable 0 T),← intervalIntegral.integral_smul]; rfl
  have e2 : (6:ℝ) • kernel197 U 0 false-Bloc U T=(6:ℝ) • ∫ t in (0)..T,returnMatrix203 U t := by
    rw [intervalIntegral.integral_of_le hT,← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp only [Bloc,sub_sub_cancel]
  rw [e1,← e2,map_sub,hL,hL,ContinuousLinearMap.sub_apply]

/-- **The insertion, the static part and the descent combine to `𝒫-B_{\rm loc}`.** -/
theorem grade_combine (U : Matrix I I ℝ) {T : ℝ} (hT : 0 ≤ T) {j : ℕ} (φ : Ten J j →L[ℝ] ℝ)
    (Pc : Ten J j →L[ℝ] Ten J j) (Z ZP : Ten J j) {Xs Xd b0 jf S3 P2 es ed : ℝ}
    (hs : |Xs-(b0*jf*φ (Pc Z)-b0*jf*φ (Pc ZP)-S3-b0*jf*φ (cSum (j:=j) ((6:ℝ) • kernel197 U 0 false) Z))| ≤ es)
    (hd : |Xd-(b0*jf*φ ((∫ t in (0)..T,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten J j →L[ℝ] Ten J j))) Z)-P2)| ≤ ed) :
    |Xs+Xd-(b0*jf*φ (Pc Z-cSum (j:=j) (Bloc U T) Z)-b0*jf*φ (Pc ZP)-S3-P2)| ≤ es+ed := by
  rw [tret_eq U hT Z,map_sub] at hd
  rw [map_sub]
  have := abs_add_le (Xs-(b0*jf*φ (Pc Z)-b0*jf*φ (Pc ZP)-S3-b0*jf*φ (cSum (j:=j) ((6:ℝ) • kernel197 U 0 false) Z)))
    (Xd-(b0*jf*(φ (cSum (j:=j) ((6:ℝ) • kernel197 U 0 false) Z)-φ (cSum (j:=j) (Bloc U T) Z))-P2))
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add hs hd))
  congr 1; ring

/-- **`𝒫-B_{\rm loc}` in the test**: through `D_T`, the le:gr-shift and le:gr-loc second lines. -/
theorem grade_loc_split (U : Matrix I I ℝ) (DTm : Matrix J J ℝ) {T : ℝ} {j : ℕ} (φ : Ten J j →L[ℝ] ℝ) {cφ : ℝ}
    (hφ : ∀ W,|φ W| ≤ cφ*‖W‖) (Pc : Ten J j →L[ℝ] Ten J j) (Z : Ten J j) :
    |φ (Pc Z-cSum (j:=j) (Bloc U T) Z)| ≤ cφ*‖Pc Z-cSum (j:=j) DTm Z‖+|φ (cSum (j:=j) DTm Z-cSum (j:=j) (Bloc U T) Z)| := by
  have e : Pc Z-cSum (j:=j) (Bloc U T) Z=(Pc Z-cSum (j:=j) DTm Z)+(cSum (j:=j) DTm Z-cSum (j:=j) (Bloc U T) Z) := by abel
  rw [e,map_add]
  exact (abs_add_le _ _).trans (by linarith [hφ (Pc Z-cSum (j:=j) DTm Z)])

end
end SlabHeat3D
