import SlabHeat3D.FiniteHarmonics
import SlabHeat3D.AmplitudeStrip
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace HarmonicRule
variable {r δ K : ℝ} (R : HarmonicRule r δ)

instance : NeZero R.size := ⟨R.pos.ne'⟩

def sample (n : ℤ) (f : ℂ → ℂ) := gridMean (n:ZMod R.size) f

theorem weighted_sum {D : ℝ} (kp : 0≤K) (dp : 0≤D) {v : ℤ → ℝ}
    (h : ∀ n ∈ R.modes,v n≤K*R.weight n*D) :
    (∑ n ∈ R.modes,v n)≤K*spectralMass r*D := by
  apply (sum_le_sum h).trans
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R.mass kp) dp

theorem slice (kp : 0≤K) (f : ℂ → ℂ → ℂ)
    (hr : ∀ t : ℝ,StripData r K (f t))
    (hc : ∀ z : ℂ,|z.im|≤r → StripData r K (fun t => f t z))
    {n : ℤ} (hn : n∈R.modes) :
    StripData r (K*R.weight n) (fun z => R.sample n (fun t => f t z)) := by
  have g := grid_mean_strip (n:ZMod R.size) f hr
  exact ⟨g.periodic,g.diff,fun z hz => (R.estimate kp (hc z hz)).1 n hn⟩

theorem expand (kp : 0≤K) {f : ℂ → ℂ} (hf : StripData r K f) (t : ℝ)
    {D : ℝ} (dp : 0≤D) (v : ℤ → ℂ)
    (hv : ∀ n ∈ R.modes,‖R.sample n f-v n‖≤K*R.weight n*D) :
    ‖f t-∑ n ∈ R.modes,v n*harmonic n t‖≤K*(δ+spectralMass r*D) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ R.modes,R.sample n f*harmonic n t) _).trans
  rw [←sum_sub_distrib,mul_add,←mul_assoc K (spectralMass r)]
  apply add_le_add ((R.estimate kp hf).2 t)
  apply (norm_sum_le _ _).trans
  apply R.weighted_sum kp dp
  intro n hn
  rw [←sub_mul,norm_mul,harmonic_norm,mul_one]
  exact hv n hn

def firstSlice (f : AngleTripleFn) (i : ℤ) (x y : ℂ) := R.sample i (fun t => f t x y)
def secondSlice (f : AngleTripleFn) (i j : ℤ) (y : ℂ) := R.sample j (fun x => R.firstSlice f i x y)
def coefficient (f : AngleTripleFn) (i j k : ℤ) := R.sample k (R.secondSlice f i j)

theorem slice_bounds (rp : 0<r) (kp : 0≤K) {f : AngleTripleFn} (hf : TripleStrip r K f)
    {i : ℤ} (hi : i∈R.modes) :
    (∀ y : ℝ,StripData r (K*R.weight i) (fun x => R.firstSlice f i x y)) ∧
    (∀ j ∈ R.modes,StripData r (K*R.weight i*R.weight j) (R.secondSlice f i j)) := by
  have re (x : ℝ) : |(x:ℂ).im|≤r := by simpa using rp.le
  have a (y : ℂ) (hy : |y.im|≤r) :
      StripData r (K*R.weight i) (fun x => R.firstSlice f i x y) :=
    R.slice kp (fun t x => f t x y) (fun t => hf.second _ _ (re t) hy)
      (fun x hx => hf.first _ _ hx hy) hi
  have b (x : ℝ) : StripData r (K*R.weight i) (R.firstSlice f i x) :=
    R.slice kp (fun t y => f t x y) (fun t => hf.third _ _ (re t) (re x))
      (fun y hy => hf.first _ _ (re x) hy) hi
  exact ⟨fun y => a _ (re y),fun _ hj =>
    R.slice (mul_nonneg kp (R.nonneg i)) (R.firstSlice f i) b a hj⟩

theorem coefficient_bound (rp : 0<r) (kp : 0≤K) {f : AngleTripleFn} (hf : TripleStrip r K f)
    {i j k : ℤ} (hi : i∈R.modes) (hj : j∈R.modes) (hk : k∈R.modes) :
    ‖R.coefficient f i j k‖≤K*R.weight i*R.weight j*R.weight k :=
  (R.estimate (mul_nonneg (mul_nonneg kp (R.nonneg i)) (R.nonneg j))
    ((R.slice_bounds rp kp hf hi).2 j hj)).1 k hk
end HarmonicRule

end
end SlabHeat3D
