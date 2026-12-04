import SlabHeat3D.NonstationaryWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

theorem carrier_line {u : Control} (hm : 0<u.1) (t : ℝ) (d y : RealTriple) :
    HasLineDerivAt ℝ (fun z => carrier t (phase u.1 u.2 z))
      ((-(t:ℂ)*I)*carrier t (phase u.1 u.2 y)*(first u.1 u.2 y d : ℂ)) y d := by
  have a (x v : ℝ) : HasDerivAt (fun r : ℝ => x+r*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  have k : Along (fun r : ℝ => y+r • d) d 0 := ⟨a _ _,a _ _,a _ _⟩
  have q := ((((phase_along hm k u.2).const_mul (-t)).ofReal_comp).mul_const I).cexp
  simp only [zero_smul,add_zero] at q
  apply q.congr_deriv
  unfold carrier
  push_cast
  ring

theorem weight_line {a : AngularPoint → ℂ} (sm : Differentiable ℝ a)
    (u : Control) (d y : RealTriple) :
    HasLineDerivAt ℝ (fun z => a (u,z)) (fderiv ℝ a (u,y) (0,d)) y d := by
  have k : HasDerivAt (fun r : ℝ => (u,y+r • d)) (0,d) 0 :=
    (hasDerivAt_const 0 u).prodMk (by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y)
  have s := (sm _).hasFDerivAt.comp_hasDerivAt 0 k
  simp only [zero_smul,add_zero] at s
  exact s

theorem slope_parts {a : AngularPoint → ℂ} {d : RealTriple}
    (h : AwaySlope d a) (sm : ContDiff ℝ 1 a) (u : Control) (t : ℝ) :
    (∫ y, angleWave u t (slopeD d a) y)=
      (t:ℂ)*I*(∫ y, angleWave u t a y) := by
  letI : (volume : Measure RealTriple).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  let F := fun y => carrier t (phase u.1 u.2 y)
  let D := fun y => (-(t:ℂ)*I)*F y*(first u.1 u.2 y d : ℂ)
  let G := fun y => divideSlope d a (u,y)
  have eq : (fun y => D y*G y)=fun y => (-(t:ℂ)*I)*angleWave u t a y := by
    funext y
    by_cases k : (u,y) ∈ tsupport a
    · have nz := Complex.ofReal_ne_zero.mpr (h.regular _ k).2
      unfold D G F divideSlope angleWave
      field_simp
    simp [G,divideSlope,angleWave,image_eq_zero_of_notMem_tsupport k]
  have i : Integrable (fun y => D y*G y) := by
    rw [eq]
    exact (compact_angle_integrable h.compact sm.continuous u t).const_mul _
  have cp : HasCompactSupport (divideSlope d a) :=
    IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) divide_support
  have j := compact_angle_integrable cp (h.smooth sm).continuous u t
  have l := compact_angle_integrable h.next.compact
    (h.smooth_next sm (show (0:WithTop ℕ∞)+1≤1 by simp)).continuous u t
  have df (y) (hy : y ∈ tsupport G) : HasLineDerivAt ℝ F (D y) y d := by
    have sub : (u,y) ∈ tsupport (divideSlope d a) :=
      tsupport_comp_subset_preimage _ (continuous_const.prodMk continuous_id) hy
    exact carrier_line (h.regular _ (divide_support sub)).1 t d y
  have q := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := F) (g := G) (f' := D)
    (g' := fun y => slopeD d a (u,y)) i l j df
    (fun y _ => weight_line ((h.smooth sm).differentiable one_ne_zero) u d y)
  change (∫ y, angleWave u t (slopeD d a) y)= -(∫ y, D y*G y) at q
  rw [q,eq,integral_const_mul,neg_mul,neg_mul,neg_neg]
end Dispersion

end
end SlabHeat3D
