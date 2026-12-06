import SlabHeat3D.ShortPeriodicGap
import SlabHeat3D.ShortPhaseRows
import SlabHeat3D.ShortIntegratedGap
import SlabHeat3D.ReturnCut
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Sq" => Matrix J J ℂ

def periodicIntegral (ν T : ℝ) (D : Sq) : Quad :=
  fun i j => ∫ t in Ioc 0 T,periodicOutput ν D t i j

/-- The second term keeps the true full-clock source and the native Wick map. -/
def shortTestGap (U : Root) (ν ε B L ξ : ℝ) (A : Quad) (D : Sq) :=
  let T := B*n
  let H := integratedHessian (Ioc 0 (min L T)) (fourthOutput U A) ξ
  let P := periodicIntegral ν (min L T) D
  max (hsDistance H P)
    ‖sourceRead ν 1 ε T ξ (fourthWick U H)-sourceRead ν 1 ε T ξ (fourthWick U P)‖

def shortTestBound (ν B L K C ξ w δ e : ℝ) :=
  max 1 (shortSourceCost ν B)*(L*
    (|ξ| *L*(shortInputCost ν*(Real.sqrt 2*K))+shortInputCost ν*w+
      shortPeriodicCost ν C δ e))

theorem short_periodic_read (hn : 0<n) {B L K C : ℝ} (hb : 0≤B) (hl : 0≤L)
    (k : 0≤K) (c : 0≤C) (ξ : ℝ) {A : Quad} {D : Sq} (a : PairBound A K) (d : PairBound D C) :
    shortTestGap W ν ε B L ξ A D≤shortTestBound ν B L K C ξ (hsDistance A D)
      (hsDistance (complexChart W) (complexChart (bareRoot ν n M)))
      (shortCovarianceCost ν*(1+L)*(ε+Real.sqrt (1/((n:ℝ)+1)))) := by
  let T := min L (B*n)
  let H := integratedHessian (Ioc 0 T) (fourthOutput W A) ξ
  let P := periodicIntegral ν T D
  let E := |ξ| *L*(shortInputCost ν*(Real.sqrt 2*K))+shortInputCost ν*hsDistance A D+
    shortPeriodicCost ν C (hsDistance (complexChart W) (complexChart (bareRoot ν n M)))
      (shortCovarianceCost ν*(1+L)*(ε+Real.sqrt (1/((n:ℝ)+1))))
  have p : 0≤T := le_min hl (by positivity)
  have q (t : ℝ) (u : t ∈ Icc (0:ℝ) T) :
      hsDistance (fun i j => portPhase ξ t*fourthOutput W A t i j) (periodicOutput ν D t)≤E := by
    have v : t ∈ Icc (0:ℝ) L := ⟨u.1,u.2.trans (min_le_left _ _)⟩
    exact (hs_distance_triangle _ (fourthOutput W D t) _).trans
      (add_le_add (short_phase_rows hν he hs k a v D ξ) (short_periodic_gap hν he hs c d v))
  have ep : 0≤E := (Real.sqrt_nonneg _).trans (q 0 ⟨le_rfl,p⟩)
  have g : hsDistance H P≤L*E :=
    (short_integral_gap p (fun i j => (phase_cont ξ).mul (fourth_output_cont W A i j))
      (periodic_output_cont ν D) q).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ep)
  have r := short_source_cost_nonneg ν B
  exact max_le (g.trans (le_mul_of_one_le_left (mul_nonneg hl ep) (le_max_left _ _)))
    ((short_read_hs hν he hs hn hb ξ H P).trans
      (mul_le_mul (le_max_right _ _) g (Real.sqrt_nonneg _) (r.trans (le_max_right _ _))))

end
end SlabHeat3D
