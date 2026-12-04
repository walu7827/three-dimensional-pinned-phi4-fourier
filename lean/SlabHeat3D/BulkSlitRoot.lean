import SlabHeat3D.ContourRootRegularity
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace SlabHeat3D
open Complex Set Filter
open scoped Topology
noncomputable section

/-- Complement of the two closed propagation bands for positive bulk mass. -/
def offBulkBands (d : ℝ) : Set ℂ := {z | z.re≠0 ∨ z.im^2<d ∨ d+4<z.im^2}

theorem isOpen_offBulkBands (d : ℝ) : IsOpen (offBulkBands d) := by
  exact (isOpen_ne_fun Complex.continuous_re continuous_const).union
    ((isOpen_lt (Complex.continuous_im.pow _) continuous_const).union (isOpen_lt continuous_const (Complex.continuous_im.pow _)))

theorem off_bands_root_exists {d : ℝ} (hd : 0<d) {z : ℂ} (h : z∈offBulkBands d) :
    ∃ u : ℂ,u≠0 ∧ ‖u‖<1 ∧ bulkRelation d z u := by
  rcases h with re|off
  · exact contour_root_exists hd (Or.inl re)
  by_cases re : z.re≠0
  · exact contour_root_exists hd (Or.inl re)
  push Not at re
  let D := 2+(d:ℂ)+z^2
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (D^2-4) (by decide : 0<2)
  let p := (D+s)/2
  let q := (D-s)/2
  have prod : p*q=1 := by dsimp only [p,q]; linear_combination -hs/4
  have sum : p+q=D := by dsimp only [p,q]; ring
  have hp : p≠0 := by intro h; simp [h] at prod
  have hq : q≠0 := by intro h; simp [h] at prod
  have inv : q=p⁻¹ := by rw [←one_div]; exact (eq_div_iff hp).mpr ((mul_comm _ _).trans prod)
  have rel : bulkRelation d z p := by unfold bulkRelation; rw [←inv]; exact sum
  have neq : ‖p‖≠1 := by
    intro unit
    have ns : normSq p=1 := by rw [Complex.normSq_eq_norm_sq,unit,one_pow]
    have eq := congrArg Complex.re rel
    simp only [Complex.add_re,Complex.inv_re,ns,div_one,Complex.ofReal_re,Complex.re_ofNat,pow_two,Complex.mul_re,re,zero_mul,zero_sub] at eq
    have up := (Complex.abs_re_le_norm p).trans_eq unit
    obtain ⟨lo,hi⟩ := abs_le.mp up
    rcases off with o|o <;> nlinarith only [lo,hi,eq,o]
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨p,hp,h,rel⟩
  · refine ⟨q,hq,by rw [inv,norm_inv]; exact inv_lt_one_of_one_lt₀ h,?_⟩
    unfold bulkRelation; rw [inv,inv_inv,add_comm]; exact rel

theorem off_bands_root_spec {d : ℝ} (hd : 0<d) {z : ℂ} (hz : z∈offBulkBands d) :
    let u := contourSmallRoot d z
    u≠0 ∧ ‖u‖<1 ∧ bulkRelation d z u := by
  have e := off_bands_root_exists hd hz
  simp only [contourSmallRoot,dif_pos e]; exact e.choose_spec

theorem continuousAt_off_bands_root {d : ℝ} (hd : 0<d) {z : ℂ} (hz : z∈offBulkBands d) :
    ContinuousAt (contourSmallRoot d) z := by
  let u := contourSmallRoot d
  obtain ⟨vu,sv,b⟩ := off_bands_root_spec hd hz
  apply Metric.tendsto_nhds.mpr; intro ε ep
  have c : Tendsto (fun w : ℂ => w^2) (𝓝 z) (𝓝 (z^2)) := (continuous_id.pow 2).continuousAt
  have near := Metric.tendsto_nhds.mp c (ε*(1-‖u z‖)) (mul_pos ep (sub_pos.mpr sv))
  filter_upwards [(isOpen_offBulkBands d).mem_nhds hz,near] with w hw h
  obtain ⟨wu,sw,a⟩ := off_bands_root_spec hd hw
  rw [dist_eq_norm,norm_sub_rev] at h
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_right ((bulk_root_separation wu vu sw.le sv a b).trans_lt h) (sub_nonneg.mpr sv.le)

/-- The physical branch is holomorphic on both sides and across the real
frequency gaps. The formula retains the two square-root thresholds. -/
theorem off_bands_root_derivative {d : ℝ} (hd : 0<d) {z : ℂ} (hz : z∈offBulkBands d) :
    let u := contourSmallRoot d z
    HasDerivAt (contourSmallRoot d) (-(z+z)*(u*u)/(1-u*u)) z := by
  intro u
  let r := contourSmallRoot d
  obtain ⟨zu,sz,b⟩ := off_bands_root_spec hd hz
  have c := continuousAt_off_bands_root hd hz
  have nz : 1-u*u≠0 := by rw [←sq]; exact decaying_root_off_threshold sz
  have cc : ContinuousAt (fun w => -(w+z)*(r w*u)/(1-r w*u)) z :=
    ((continuousAt_id.add continuousAt_const).neg.mul (c.mul continuousAt_const)).div
      (continuousAt_const.sub (c.mul continuousAt_const)) nz
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Tendsto.congr' _ (cc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_offBulkBands d).mem_nhds hz),self_mem_nhdsWithin] with w hw hne
  have ne : w≠z := hne
  obtain ⟨wu,sw,a⟩ := off_bands_root_spec hd hw
  have pair : ‖r w*u‖<1 := by rw [norm_mul]; exact (mul_lt_mul_of_pos_right sw (norm_pos_iff.mpr zu)).trans_le (by simpa using sz.le)
  have nz' : 1-r w*u≠0 := by intro e; rw [←sub_eq_zero.mp e,norm_one] at pair; exact lt_irrefl _ pair
  have id : (r w-u)*(1-r w*u)=(z^2-w^2)*(r w*u) := by
    linear_combination -u*(bulk_polynomial wu a)+r w*(bulk_polynomial zu b)
  change -(w+z)*(r w*u)/(1-r w*u)=slope r z w
  rw [slope_def_field]; field_simp [nz',sub_ne_zero.mpr ne]; linear_combination -id

end
end SlabHeat3D
