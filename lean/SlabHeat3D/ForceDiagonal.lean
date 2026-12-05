import SlabHeat3D.InternalMass
import SlabHeat3D.PacketSourceFrequency
import SlabHeat3D.TriangleGenerator
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

/-- R13 §3, before (114). The derivative is in the physical momentum. -/
def forceDiagonal (V : Root) (F : Ph → ℂ) (i : I) :=
  ∫ x : Ph,(x.1 i:ℂ)*fderiv ℝ F x (momentumDirection i) ∂referenceGibbs V

/-- Bilinear contraction with real energy rows, including complex frequencies. -/
def forcePair (A : Quad) (v w : J → ℝ) :=
  cPair A (fun a => (v a:ℂ)) (fun a => (w a:ℂ))

theorem force_pair_bound {A : Quad} {K : ℝ} (ha : PairBound A K) (v w : J → ℝ) :
    ‖forcePair A v w‖≤K*Real.sqrt (v ⬝ᵥ v)*Real.sqrt (w ⬝ᵥ w) := by
  simpa only [forcePair,cLength,cMass,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    dotProduct,←pow_two] using ha (fun a => (v a:ℂ)) (fun a => (w a:ℂ))

theorem force_site_bounds {A : Quad} {K : ℝ} (hk : 0≤K) (ha : PairBound A K) (i : I) :
    ‖forcePair A (prow i) (qrow i)‖≤K*(1/ν) ∧
    ‖forcePair A (qrow i) (qrow i)‖≤K*(1/ν)*(1/ν) := by
  have e : prow i ⬝ᵥ prow i=1 := by simp
  have l : Real.sqrt (qrow i ⬝ᵥ qrow i)≤1/ν := by
    rw [site_record_variance hν he hs]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by simpa only [div_pow,one_pow] using
      ((physical_hartree_self_consistent (n:=n) (M:=M) hν unitSpring he hs).1 i).2⟩
  constructor
  · refine (force_pair_bound ha _ _).trans ?_
    rw [e,Real.sqrt_one,mul_one]
    exact mul_le_mul_of_nonneg_left l hk
  · refine (force_pair_bound ha _ _).trans ?_
    gcongr

theorem force_pair_integral {s : Set ℝ} {A : ℝ → Quad}
    (h : ∀ a b,IntegrableOn (fun t => A t a b) s) (ξ : ℝ) (v w : J → ℝ) :
    IntegrableOn (fun t => portPhase ξ t*forcePair (A t) v w) s ∧
    forcePair (integratedHessian s A ξ) v w=∫ t in s,portPhase ξ t*forcePair (A t) v w := by
  have k (a b) : IntegrableOn (fun t => portPhase ξ t*A t a b) s := by
    refine (h a b).norm.mono' ((phase_cont ξ).aestronglyMeasurable.mul
      (h a b).aestronglyMeasurable) ?_
    filter_upwards with t
    simp [port_phase_unit]
  have e (t) : portPhase ξ t*forcePair (A t) v w=
      cPair (fun a b => portPhase ξ t*A t a b) (fun a => (v a:ℂ)) (fun a => (w a:ℂ)) := by
    simp only [forcePair,cPair,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp_rw [e]
  exact ⟨integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
    ((k a b).const_mul _).mul_const _,input_pair_integral k _ _⟩

end
end SlabHeat3D
