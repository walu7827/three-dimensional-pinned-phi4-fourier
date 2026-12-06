import SlabHeat3D.SlabContourTruncation
namespace SlabHeat3D
open Complex MeasureTheory
noncomputable section

theorem continuous_vertical_point (x : ℝ) : Continuous (verticalPoint x) := by
  have e : verticalPoint x=fun y : ℝ => (x:ℂ)+(y:ℂ)*I := by funext y; apply Complex.ext <;> simp [verticalPoint]
  rw [e]; fun_prop

theorem bulk_root_separation {d : ℝ} {z w u v : ℂ} (hu : u≠0) (hv : v≠0) (su : ‖u‖≤1)
    (sv : ‖v‖<1) (a : bulkRelation d z u) (b : bulkRelation d w v) :
    ‖u-v‖*(1-‖v‖)≤‖w^2-z^2‖ := by
  have h : (u-v)*(1-u*v)=(w^2-z^2)*(u*v) := by
    linear_combination -v*(bulk_polynomial hu a)+u*(bulk_polynomial hv b)
  have pair : ‖u*v‖≤‖v‖ := by simpa [norm_mul] using mul_le_mul_of_nonneg_right su (norm_nonneg v)
  have lo : 1-‖v‖≤‖1-u*v‖ := by have := norm_sub_norm_le (1:ℂ) (u*v); rw [norm_one] at this; linarith only [this,pair]
  calc
    _ ≤ ‖u-v‖*‖1-u*v‖ := mul_le_mul_of_nonneg_left lo (norm_nonneg _)
    _ = ‖w^2-z^2‖*‖u*v‖ := by rw [←norm_mul,h,norm_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (pair.trans sv.le) (norm_nonneg (w^2-z^2))

/-- Continuity of the actual selected decaying root along either vertical line.
The distance of the root at the base point to the unit circle is enough. -/
theorem continuous_contour_root {d x : ℝ} (hd : 0<d) (hx : x≠0) :
    Continuous (fun y => contourSmallRoot d (verticalPoint x y)) := by
  let z := verticalPoint x
  let r := fun y => contourSmallRoot d (z y)
  have sp (y : ℝ) := contour_small_root_spec hd (z:=z y) (Or.inl hx)
  have cont : Continuous (fun y => (z y)^2) := (continuous_vertical_point x).pow _
  apply continuous_iff_continuousAt.mpr; intro y
  apply Metric.continuousAt_iff.mpr; intro ε he
  obtain ⟨u,s,b⟩ := sp y
  obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=y)) (ε*(1-‖r y‖)) (mul_pos he (sub_pos.mpr s))
  refine ⟨δ,dp,?_⟩; intro y' hy
  obtain ⟨v,t,a⟩ := sp y'
  have diff := bulk_root_separation v u t.le s a b
  have close := near hy
  rw [dist_eq_norm,norm_sub_rev] at close
  rw [dist_eq_norm]; exact lt_of_mul_lt_mul_right (diff.trans_lt close) (sub_nonneg.mpr s.le)

end
end SlabHeat3D
