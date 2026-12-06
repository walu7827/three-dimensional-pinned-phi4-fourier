import SlabHeat3D.ContourRootRegularity
namespace SlabHeat3D
open Matrix Complex Finset MeasureTheory
noncomputable section

theorem continuous_left_transfer {a : ℝ → ℕ → ℂ} {b : ℝ → ℂ} (ha : ∀ j,Continuous (fun y => a y j))
    (hb : Continuous b) : ∀ j,Continuous (fun y => leftTransfer (a y) (b y) j)
  | 0 => hb
  | 1 => continuous_const
  | j+2 => ((ha j).mul (continuous_left_transfer ha hb (j+1))).sub (continuous_left_transfer ha hb j)

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {n M : ℕ} [NeZero M]

theorem measurable_mode_truncation {x : ℝ} (hx : x≠0) (k : Face M) (i j : Fin (n+1)) (J : ℕ) :
    Measurable (fun y => modeTruncationError hν hε hs n M k i j (verticalPoint x y) J) := by
  let z := verticalPoint x
  let W := fun y => slabModePencil hν hε hs n M k (z y)
  let r := fun y => contourSmallRoot (slabBulkMass hν hε hs n M k) (z y)
  let u := fun y => slabTransfer hν hε hs n M k (z y)
  have zc : Continuous z := continuous_vertical_point x
  have zm := zc.measurable
  have dp : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε (le_refl ε) hs k).1
  have rm : Measurable r := (continuous_contour_root dp hx).measurable
  have uc (s : ℕ) : Continuous (fun y => u y s) := by
    apply continuous_left_transfer _ (continuous_const.sub zc)
    intro a
    unfold normalCoefficient
    split <;> fun_prop
  have um (s : ℕ) := (uc s).measurable
  have wc : Continuous W := by
    apply continuous_pi; intro l; apply continuous_pi; intro m
    dsimp only [W,slabModePencil,wavePencil,Matrix.add_apply]
    by_cases h : l=m
    · subst m; simp only [Matrix.diagonal_apply_eq]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ h,add_zero]; exact continuous_const
  have im : Measurable (fun y => (W y)⁻¹ i j) := by
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact wc.matrix_det.measurable.inv.mul ((continuous_pi_iff.mp (continuous_pi_iff.mp wc.matrix_adjugate i) j).measurable)
  let A := fun y => slabFaceA hν hε hs n M k (z y) (r y)
  let B := fun y => slabFaceB hν hε hs n M k (z y) (r y)
  have am : Measurable A := by
    change Measurable (fun y => r y^_*(u y _-r y*u y _))
    fun_prop
  have bm : Measurable B := by
    change Measurable (fun y => (r y)⁻¹^_*(r y*u y _-r y^2*u y _))
    fun_prop
  have qm : Measurable (fun y => slabRoundTrip hν hε hs n M k (z y) (r y)) := by
    change Measurable (fun y => (B y/A y)^2*r y^(2*n)); fun_prop
  have fm : Measurable (fun y => slabNumerator hν hε hs n M k (z y) (r y) i j) := by
    dsimp only [slabNumerator,scaledTransfer]
    change Measurable (fun y => r y*(1-r y^2)*(r y^_*(r y^_*u y _)*(r y^_*u y _))/A y^2)
    fun_prop
  apply im.sub
  change Measurable (fun y => slabNumerator hν hε hs n M k (z y) (r y) i j*
    ∑ p ∈ range J,(slabRoundTrip hν hε hs n M k (z y) (r y))^p)
  exact fm.mul (Finset.measurable_fun_sum _ (fun p _ => qm.pow_const p))

end
end SlabHeat3D
