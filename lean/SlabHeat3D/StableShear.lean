import SlabHeat3D.LevelType
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def testCubic (e n : Direction) (third : Bool) (p : ℝ) :=
  let d := e+p • n
  cubicForm (if third then d else n) d

private theorem test_radius (e n : Direction) (j : Bool) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p r : ℝ, |p|≤24 → |r|≤24 → |p-r|≤δ →
      |testCubic e n j p-testCubic e n j r|≤1/32 := by
  have c : Continuous (testCubic e n j) := by
    cases j <;> unfold testCubic <;> simp only [Bool.false_eq_true,↓reduceIte,cubicForm] <;> fun_prop
  obtain ⟨δ,a,k⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a := (-24:ℝ)) (b := 24)).uniformContinuousOn_of_continuous c.continuousOn)
      (1/32) (by norm_num)
  refine ⟨δ,a,fun p r hp hr d => ?_⟩
  simpa only [Real.dist_eq] using k p (abs_le.mp hp) r (abs_le.mp hr) (by rwa [Real.dist_eq])

/-- A single slope tolerance works in both coordinate systems and for
both possible derivative orders. -/
theorem common_shear_radius :
    ∃ δ : ℝ, 0<δ ∧ ∀ e n, axesPair e n → ∀ p : ℝ, |p|≤24 →
      ∃ j : Bool, ∀ r : ℝ, |r|≤24 → |p-r|≤δ → 3/32≤|testCubic e n j r| := by
  obtain ⟨a,ha,A⟩ := test_radius ey ex true
  obtain ⟨b,hb,B⟩ := test_radius ey ex false
  obtain ⟨c,hc,C⟩ := test_radius ex ey true
  obtain ⟨d,hd,D⟩ := test_radius ex ey false
  let δ := min (min a b) (min c d)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro e n h p hp
  have k (j : Bool) (u : 1/8≤|testCubic e n j p|) (r : ℝ) (hr : |r|≤24)
      (l : |p-r|≤δ) : 3/32≤|testCubic e n j r| := by
    have v : |testCubic e n j p-testCubic e n j r|≤1/32 := by
      simp only [δ,le_min_iff] at l
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases j
      · exact B p r hp hr l.1.2
      · exact A p r hp hr l.1.1
      · exact D p r hp hr l.2.2
      · exact C p r hp hr l.2.1
    linarith only [u,v,abs_sub_abs_le_abs_sub (testCubic e n j p) (testCubic e n j r)]
  rcases shear_cubic_gap h p with g|g
  · exact ⟨true,k true g⟩
  · exact ⟨false,k false g⟩

theorem stable_quotient {a b A B η : ℝ} (ha : 1/4≤|a|) (hb : |b|≤2)
    (hu : |a|≤9/4) (he : η≤1/8) (x : |a-A|≤η) (z : |b-B|≤η) :
    1/8≤|A| ∧ |A|≤3 ∧ |B|≤3 ∧ |-b/a|≤24 ∧ |-b/a- -B/A|≤200*η := by
  have l : 1/8≤|A| := by linarith only [ha,he,x,abs_sub_abs_le_abs_sub a A]
  have u : |A|≤3 := by linarith only [hu,he,x,abs_le.mp (abs_abs_sub_abs_le a A)]
  have v : |B|≤3 := by linarith only [hb,he,z,abs_le.mp (abs_abs_sub_abs_le b B)]
  have na : a≠0 := abs_pos.mp (by linarith)
  have nA : A≠0 := abs_pos.mp (by linarith)
  have p : |-b/a|≤24 := by
    rw [abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr na)]
    linarith
  refine ⟨l,u,v,p,?_⟩
  rw [show -b/a- -B/A=((-b/a)*(A-a)+(B-b))/A by field_simp; ring,
    abs_div,div_le_iff₀ (abs_pos.mpr nA)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm A a,abs_sub_comm B b]
  have pos := (abs_nonneg _).trans x
  nlinarith only [mul_le_mul p x (abs_nonneg _) (by norm_num),z,mul_le_mul_of_nonneg_left l pos]

end Dispersion

end
end SlabHeat3D
