import SlabHeat3D.ShortPropagator
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
def shortChart (H : Root) : RM := Matrix.fromBlocks H 0 0 1

omit [NeZero M] in
theorem short_chart_entry (H : Root) (a b : J) :
    shortChart H a b=chartEntry H a b := by
  cases a <;> cases b <;> simp [shortChart,chartEntry,Matrix.one_apply]

theorem short_chart_q (H : Root) (x : J → ℝ) (i : I) :
    (shortChart H *ᵥ x) (.inl i)=(H *ᵥ (fun j => x (.inl j))) i := by
  simpa only [mulVec,dotProduct,short_chart_entry] using chart_entry_left H x i

theorem short_chart_p (H : Root) (x : J → ℝ) (i : I) :
    (shortChart H *ᵥ x) (.inr i)=x (.inr i) := by
  simpa only [mulVec,dotProduct,short_chart_entry] using chart_entry_right H x i

theorem short_chart_mul (H D : Root) : shortChart H*shortChart D=shortChart (H*D) := by
  simp [shortChart,Matrix.fromBlocks_multiply]

omit [NeZero M] in
theorem short_chart_one : shortChart (1 : Root)=1 := by
  ext i j
  cases i <;> cases j <;> simp [shortChart,Matrix.one_apply]

theorem short_chart_inverse (H : Root) (p : H.PosDef) :
    shortChart H*shortChart H⁻¹=1 ∧ shortChart H⁻¹*shortChart H=1 := by
  have u := H.isUnit_iff_isUnit_det.mp p.isUnit
  rw [short_chart_mul,short_chart_mul,mul_nonsing_inv H u,nonsing_inv_mul H u,short_chart_one]
  exact ⟨rfl,rfl⟩

def shortCov (H : Root) (g : I → ℝ) (u : ℝ) : RM :=
  shortProp (shortDrift H g) u * shortChart H⁻¹

/-- R5 §3. The periodic board has no boundary damping and uses the
bare three-direction periodic stiffness, with the same n and M. -/
def periodicTwoTime (ν : ℝ) (u : ℝ) : Mat :=
  complexStiffness (shortCov (barePeriodic ν n M) 0 u)

private theorem native_solution (x : Phase n M) (u : ℝ) :
    shortProp (shortDrift K friction) u *ᵥ energyChart 1 x =
      energyChart 1 (hartreeState U U⁻¹ u x) := by
  let y := fun t => hartreeState U U⁻¹ t x
  have h (s : ℝ) : HasDerivAt (fun t => energyChart 1 (y t))
      (shortDrift K friction *ᵥ energyChart 1 (y s)) s := by
    have d := physical_hartree_state_derivative hν oneSpring he hs x s
    apply hasDerivAt_pi.mpr
    intro a
    cases a with
    | inl i =>
      rw [short_drift_q]
      simpa [energyChart,y] using hasDerivAt_pi.mp d.fst i
    | inr i =>
      rw [short_drift_p]
      simpa [energyChart,y] using hasDerivAt_pi.mp d.snd i
  have e := short_prop_solution _ h u
  simpa only [y,physical_hartree_state_initial hν oneSpring he hs] using e

theorem native_short_cov (u : ℝ) :
    nativeTwoTime U K⁻¹ u=complexStiffness (shortCov K friction u) := by
  ext a b : 1
  let x := (K⁻¹ *ᵥ (nativeColumn b).1,(nativeColumn b).2)
  have e : energyChart 1 x=shortChart K⁻¹ *ᵥ Pi.single b 1 := by
    funext i
    cases i with
    | inl i => rw [short_chart_q]; simp [energyChart,x,nativeColumn]
    | inr i => rw [short_chart_p]; rfl
  have d := native_solution (n:=n) (M:=M) hν he hs x u
  rw [e,mulVec_mulVec,mulVec_single_one] at d
  exact congrArg Complex.ofReal (congrFun d.symm a)

end
end SlabHeat3D
