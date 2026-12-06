import SlabHeat3D.Parts44RMS
import SlabHeat3D.Parts44Gap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

def rateCost44 (ν K : ℝ) := 2*longRows44 ν K^5*gapCost44 ν

def primitiveCost44 (ν K : ℝ) := longRows44 ν K^6*gapCost44 ν

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

theorem product44_rms {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) (D : Mat) (j r y z : Fin 4) :
    siteRMS44 (fun l => primitive44 U D A j r y z l t)≤
      longRows44 ν K^4*siteRMS44 (innerPair44 D (native44 U A t y) (native44 U A t z)) := by
  obtain ⟨v,w⟩ := long44_rows p a s k h t ht
  have b := long_rows44_nonneg ν K
  have f (i) := return_frame_join b b (v i) w
  have e := row_pointwise_frame (mul_nonneg b b) (mul_nonneg b b) (f j) (f r)
  rw [show longRows44 ν K^4=(longRows44 ν K*longRows44 ν K)*
    (longRows44 ν K*longRows44 ν K) by ring]
  exact site44_frame (by positivity) e _

theorem primitive44_rms {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) (j r y z : Fin 4) :
    siteRMS44 (fun l => primitive44 U (delta44 U ν ε) A j r y z l t)≤
      ε^2*primitiveCost44 ν K := by
  have b := long_rows44_nonneg ν K
  have d := gap_cost44_nonneg p
  have e := site44_sup (by positivity) (inner44_bound p a s k h ht y z)
  exact ((product44_rms p a s k h ht (Matrix.of (delta44 U ν ε)) j r y z).trans
    (mul_le_mul_of_nonneg_left e (by positivity))).trans_eq (by unfold primitiveCost44; ring)

/-- Before integration by parts the bound has no frequency dependence. -/
theorem rate44_rms {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) (j r y z : Fin 4) :
    siteRMS44 (fun l => rate44 U (delta44 U ν ε) A j r y z l t)≤ε^2*rateCost44 ν K := by
  have b := long_rows44_nonneg ν K
  have d := gap_cost44_nonneg p
  obtain ⟨v,w⟩ := long44_rows p a s k h t ht
  have e := site44_sup (by positivity) (inner44_bound p a s k h ht y z)
  have f := period44_exchange b (v j) (v r) w
  exact ((site44_frame (by positivity) f _).trans
    (mul_le_mul_of_nonneg_left e (by positivity))).trans_eq (by unfold rateCost44; ring)

end
end SlabHeat3D.EulerSum
