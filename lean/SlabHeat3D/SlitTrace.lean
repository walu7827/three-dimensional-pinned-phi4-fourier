import SlabHeat3D.HorizontalMirrorEdges
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Calculus.DSlope
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Open half of the strip between the imaginary axis and the line at x.
The same definition covers a negative abscissa. -/
def openBank (x : ℝ) : Set ℂ := Ioo (min 0 x) (max 0 x) ×ℂ univ

theorem openBank_ne {x : ℝ} {z : ℂ} (h : z∈openBank x) : z.re≠0 := by
  have b := h.1
  rcases le_total 0 x with p|p
  · exact ne_of_gt (by simpa [min_eq_left p] using b.1)
  · exact ne_of_lt (by simpa [max_eq_left p] using b.2)

theorem vertical_ne_of_re {x : ℝ} (hx : x≠0) (y : ℝ) : verticalPoint x y≠0 :=
  fun e => hx (congrArg Complex.re e)

theorem regular_slope_eq (F : ℂ → ℂ) {z : ℂ} (hz : z≠0) :
    dslope F 0 z=(F z-F 0)/z := by rw [dslope_of_ne _ hz,slope_def_field,sub_zero]

/-- Remove the common pole before closing either half rectangle.
At zero differentiability fixes the value on both banks. -/
def bankSlope (F : ℂ → ℂ) (B : ℝ → ℂ) (y : ℝ) :=
  if y=0 then dslope F 0 0 else (B y-F 0)/verticalPoint 0 y

theorem bank_slope_limit {F : ℂ → ℂ} {B : ℝ → ℂ} {x : ℝ}
    (d0 : DifferentiableAt ℂ F 0)
    (trace : ∀ y,Tendsto F (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (B y))) (y : ℝ) :
    Tendsto (dslope F 0) (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (bankSlope F B y)) := by
  by_cases hy : y=0
  · subst y; rw [bankSlope,if_pos rfl]
    exact (continuousAt_dslope_same.mpr d0).continuousWithinAt
  rw [bankSlope,if_neg hy]
  have idlim : Tendsto id (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (verticalPoint 0 y)) := nhdsWithin_le_nhds
  have nz : verticalPoint 0 y≠0 := fun e => hy (congrArg Complex.im e)
  apply (((trace y).sub_const (F 0)).div idlim nz).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (regular_slope_eq F (fun e => openBank_ne hz (congrArg Complex.re e))).symm

theorem half_strip_extension {F : ℂ → ℂ} {B : ℝ → ℂ} {x : ℝ} (hx : x≠0)
    (d0 : DifferentiableAt ℂ F 0)
    (hol : ∀ z : ℂ,z.re∈uIcc 0 x → z.re≠0 → DifferentiableAt ℂ F z)
    (trace : ∀ y,Tendsto F (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (B y))) :
    ∃ H : ℂ → ℂ,ContinuousOn H (uIcc 0 x ×ℂ univ) ∧
      (∀ z ∈ openBank x,DifferentiableAt ℂ H z) ∧
      (∀ z : ℂ,z.re∈uIcc 0 x → z.re≠0 → H z=dslope F 0 z) ∧
      ∀ y,H (verticalPoint 0 y)=bankSlope F B y := by
  let H := extendFrom (openBank x) (dslope F 0)
  have cl : closure (openBank x)=uIcc 0 x ×ℂ univ := by
    have p : min 0 x < max 0 x := by
      rcases lt_or_gt_of_ne hx with h|h
      · rw [min_eq_right h.le,max_eq_left h.le]; exact h
      · rw [min_eq_left h.le,max_eq_right h.le]; exact h
    rw [openBank,closure_reProdIm,closure_Ioo p.ne,closure_univ]; rfl
  have di (z : ℂ) (hz : z.re∈uIcc 0 x) (nz : z.re≠0) : DifferentiableAt ℂ (dslope F 0) z :=
    (differentiableAt_dslope_of_ne (fun e => nz (congrArg Complex.re e))).mpr (hol z hz nz)
  have eq (z : ℂ) (hz : z.re∈uIcc 0 x) (nz : z.re≠0) : H z=dslope F 0 z :=
    extendFrom_eq (cl.symm ▸ (show z∈uIcc 0 x ×ℂ univ from ⟨hz,trivial⟩)) (di z hz nz).continuousAt.continuousWithinAt
  have ax (y : ℝ) := bank_slope_limit d0 trace y
  refine ⟨H,continuousOn_extendFrom cl.ge ?_,?_,eq,?_⟩
  · intro z hz
    by_cases h : z.re=0
    · have q : z=verticalPoint 0 z.im := Complex.ext h rfl
      rw [q]; exact ⟨_,ax _⟩
    exact ⟨_,(di z hz.1 h).continuousAt.continuousWithinAt⟩
  · intro z hz
    apply (di z (Ioo_subset_Icc_self hz.1) (openBank_ne hz)).congr_of_eventuallyEq
    have op : IsOpen (openBank x) := isOpen_Ioo.reProdIm isOpen_univ
    filter_upwards [op.mem_nhds hz] with w hw
    exact eq w (Ioo_subset_Icc_self hw.1) (openBank_ne hw)
  · intro y
    apply extendFrom_eq _ (ax y)
    rw [cl]; exact ⟨left_mem_uIcc,trivial⟩

end
end SlabHeat3D
