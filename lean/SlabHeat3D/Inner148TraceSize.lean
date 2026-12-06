import SlabHeat3D.Inner148Trace
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Rows" => S → J → ℂ

def traceCost148 (ν K : ℝ) := (1/ν+K)^4*diffCost148 ν

/-- The additional Δ is a diagonal read of two of the same four
rows. The other two attach to the diagonal with just one site sum. -/
theorem traceInner148_size {Y : Rows} {K : ℝ} (k : 0≤K) (h : ReturnFrame Y K)
    (b : LegPair 4) :
    layerSize (traceInner148 (diff148 U G H) (triple148 U Y) b)≤traceCost148 ν K*ε^2 := by
  let F := tripleRows148 U Y
  let B := 1/ν+K
  have r : 0≤B := by unfold B; positivity
  have f (j) : ReturnFrame (F j) B := by
    unfold F tripleRows148
    split
    · exact frameRaise148 h (le_add_of_nonneg_left (by positivity))
    · exact frameRaise148 (by simpa only [return_site_row] using return_position_frame (n:=n) (M:=M) p a s) (le_add_of_nonneg_right k)
  let D := diff148 U G H
  let w := fun l => cPair D (F (restLegs b 0) l) (F (restLegs b 1) l)
  let E := fun l => (Pi.single l (w l) : S → ℂ)
  have q := mul_nonneg (diffCost148_nonneg p) (sq_nonneg ε)
  have m := mul_nonneg r (mul_nonneg q r)
  have d (l) : cLength (E l)≤B*(diffCost148 ν*ε^2*B) := by
    have z := return_frame_column (framePair148 r q (f (restLegs b 0))
      (f (restLegs b 1)) (diff148_frame p a s)) l
    have e : cLength (E l)=‖w l‖ := by simp [E,cLength,cMass,Pi.single_apply,apply_ite]
    rw [e]
    refine le_trans ?_ z
    apply (sq_le_sq₀ (norm_nonneg _) (coeff_nonneg _)).mp
    rw [c_length_sq,cMass]
    exact single_le_sum (f:=fun i => ‖cPair D (F (restLegs b 0) i) (F (restLegs b 1) l)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ l)
  let A := attachFour148 E (F (readLeg b 0)) (F (readLeg b 1))
  have e : traceInner148 D (triple148 U Y) b=(fun x => A (x 0) (x 1)) := by
    funext x
    rw [traceInner148_point]
    simp [A,attachFour148,E,Pi.single_apply,mul_ite,w,F]
  have z := attachFour148_size r (f (readLeg b 0)) (f (readLeg b 1)) m d
  change (Real.sqrt Vol)⁻¹*cLength (fun x : J × J => A x.1 x.2)≤_ at z
  rw [cLength,cMass,←(finTwoArrowEquiv J).sum_comp] at z
  rw [e,layerSize,div_eq_inv_mul]
  exact z.trans_eq (by unfold B traceCost148; ring)

end
end SlabHeat3D.EulerSum
