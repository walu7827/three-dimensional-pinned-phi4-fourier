import SlabHeat3D.Macro190Slice
import SlabHeat3D.FiniteDensitySum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

local notation "Quad" => J → J → ℂ

private theorem enlarge190 {B C D e f : ℝ} {j : ℝ → ℂ}
    (h : TimeDensityBounds B n C e j) (k : 0≤C) (u : C≤D) (v : e≤f) :
    TimeDensityBounds B n D f j :=
  ⟨h.cont,h.short.trans v,h.long.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ k u 2) (Nat.cast_nonneg _))⟩

theorem Bounds190.mix (hn : 0<n) {B : ℝ} (hb : 0≤B)
    {A D : ℝ → Quad} {C E e f : ℝ} (cp : 0≤C) (ep : 0≤E)
    (u : Bounds190 p a s B C e A) (v : Bounds190 p a s B E f D)
    (c : ℂ) (k : ‖c‖≤1) :
    Bounds190 p a s B (2*max C E) (2*max e f) (fun y => A y+c • D y) := by
  have ht : 0≤B*n := by positivity
  constructor
  · intro t
    simp_rw [slice190_mix p a s hn ht]
    exact (u.slices t).add ((v.slices t).const_mul c)
  have eq : time148 p a s (B*n) (fun y => A y+c • D y)=
      fun t => time148 p a s (B*n) A t+c*time148 p a s (B*n) D t := by
    funext t
    change (∫ η,slice190 p a s (B*n) (fun y => A y+c • D y) η t)=_
    simp_rw [slice190_mix p a s hn ht]
    rw [integral_add (u.slices t) ((v.slices t).const_mul c),integral_const_mul]
    rfl
  rw [eq]
  let z : Bool → ℂ := fun i => if i then c else 1
  let j := fun i : Bool => time148 p a s (B*n) (if i then D else A)
  have bound (i) : TimeDensityBounds B n (max C E) (max e f) (j i) := by
    cases i
    · exact enlarge190 u.time cp (le_max_left _ _) (le_max_left _ _)
    · exact enlarge190 v.time ep (le_max_right _ _) (le_max_right _ _)
  have t := finite_time_bounds zero_le_one z (by intro i; cases i <;> simp [z,k]) j bound
  simpa [z,j,Fintype.sum_bool,add_comm] using t

/-- Put the scalar frequency weight back into the original matrix
before combining the face and packet terms. -/
theorem weighted190 (hn : 0<n) {B C e : ℝ} (hb : 0≤B)
    (b : ℝ → ℂ) (A : ℝ → Quad)
    (late : ∀ v,LatePhaseZero b n (B*n) (fun η => halfSlots (A η) v))
    (h : TimeDensityBounds B n C e
      (signedTimeDensity p zero_le_one a s b (fun η => halfSlots (A η)) (B*n))) :
    Bounds190 p a s B C e (fun y => b y • A y) := by
  have ht : 0≤B*n := by positivity
  constructor
  · intro t
    simp_rw [slice190_weight p a s hn ht]
    exact (density_slice_section p zero_le_one a hn s b _ ht
      (w:=fun _ => 0) MemLp.zero late).slices t
  have eq : time148 p a s (B*n) (fun y => b y • A y)=
      signedTimeDensity p zero_le_one a s b (fun η => halfSlots (A η)) (B*n) := by
    funext t
    exact integral_congr_ae (ae_of_all _ fun η => slice190_weight p a s hn ht b A η t)
  exact eq.symm ▸ h

end
end SlabHeat3D.EulerSum
