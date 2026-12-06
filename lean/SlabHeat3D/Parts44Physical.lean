import SlabHeat3D.Parts44Ends
import SlabHeat3D.Parts44Lift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

def remainingTrace44 (W : Root) (ν ε : ℝ) (A : Mat) (L T ξ : ℝ) :=
  sameTrace44 (delta44 W ν ε) true (long44 W A L T ξ)

def driftTrace44 (W : Root) (ν ε : ℝ) (A : Mat) (L T ξ : ℝ) :=
  let D := Matrix.of (delta44 W ν ε)
  liftPair44 (integratedDrift44 W D A 0 0 0 3 L T ξ) (integratedDrift44 W D A 0 3 0 0 L T ξ)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Δ" => Matrix.of (delta44 U ν ε)

theorem remaining44_integral (A : Mat) (L T ξ : ℝ) :
    remainingTrace44 U ν ε A L T ξ=liftPair44
      (integratedRate44 U Δ A 0 0 0 3 L T ξ) (integratedRate44 U Δ A 0 3 0 0 L T ξ) := by
  funext x y
  by_cases b : L≤T
  · unfold liftPair44 integratedRate44
    simp_rw [rate44_integral p a s Δ A _ _ _ _ _ b]
    exact r14_126_parts p a s A x y b ξ
  · rw [remainingTrace44,same44_integral p a s]
    simp [liftPair44,integratedRate44,Ioc_eq_empty (not_lt.mpr (le_of_not_ge b))]

/-- R14 (125), last same-site pair. This estimate is independent of ξ
and of the lower cut, even when the integration interval is empty. -/
theorem remaining44_uniform {A : Mat} {K L T : ℝ} (k : 0≤K) (h : PairBound A K)
    (l : 0≤L) (b : 0≤T) (ξ : ℝ) :
    size44 (remainingTrace44 U ν ε A L T ξ)≤18*T*ε^2*rateCost44 ν K := by
  have e (j r y z) : siteRMS44 (integratedRate44 U Δ A j r y z L T ξ)≤T*(ε^2*rateCost44 ν K) :=
    site44_interval (rate44_cont U Δ A j r y z) l b ξ (fun _ ht => rate44_rms p a s k h ht j r y z)
  rw [remaining44_integral p a s]
  exact ((liftPair44_size _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (e 0 0 0 3) (e 0 3 0 0)) (by norm_num))).trans_eq (by ring)

/-- R14 (126), normalized HS error on the original ordered contraction
when only the two integrals with the differentiated inner pair are kept. -/
theorem remaining44_gap {A : Mat} {K L T : ℝ} (k : 0≤K) (h : PairBound A K)
    (l : 0≤L) (b : L≤T) (ξ : ℝ) :
    rowGap Vol (remainingTrace44 U ν ε A L T ξ) (driftTrace44 U ν ε A L T ξ)≤
      ε^2*(18*primitiveCost44 ν K*(2+|ξ| * T)) := by
  rw [remaining44_integral p a s,driftTrace44]
  have e := parts44_ends p a s k h l b ξ
  exact ((liftPair44_gap _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (e 0 0 0 3) (e 0 3 0 0)) (by norm_num))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
