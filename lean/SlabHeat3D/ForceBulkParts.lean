import SlabHeat3D.ForceBulkDrift
import SlabHeat3D.ForceClockParts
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

/-- The 1/n is inside F_g. Keep both endpoints before taking norms. -/
theorem force_bulk_parts {A : Quad} (sym : ∀ a b,A a b=A b a) {L : ℝ} (hl : 0≤L)
    (ξ : ℝ) (i : I) :
    let x := fun t => forcePair (transportedHessian W A t) (qrow i) (qrow i)
    2*forcePair (bulkHessian W A L ξ) (prow i) (qrow i)=
      (n:ℂ)⁻¹*(x 0-portPhase ξ (L*n)*x (L*n)+
        ((ξ:ℂ)*Complex.I)*(∫ t in Ioc 0 (L*n),portPhase ξ t*x t)) := by
  intro x
  have e (t) : forcePair (bulkTimeHessian W A t) (prow i) (qrow i)=
      (n:ℂ)⁻¹*forcePair (transportedHessian W A t) (prow i) (qrow i) := by
    simp only [forcePair,cPair,bulkTimeHessian,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [bulkHessian,(force_pair_integral (bulk_time_integrable W A L) ξ _ _).2]
  simp_rw [e,mul_left_comm (portPhase _ _) (n:ℂ)⁻¹,integral_const_mul]
  rw [mul_left_comm,force_clock_finite (force_bulk_deriv hν he hs sym i)
    (force_pair_continuous W A _ _) (by positivity)]

theorem force_bulk_endpoint_cost {x : ℝ → ℂ} {L K : ℝ} (hl : 0≤L) (hk : 0≤K)
    (cx : Continuous x) (bx : ∀ t,0≤t → ‖x t‖≤K) (η : ℝ) (hn : 0<n) :
    ‖(n:ℂ)⁻¹*(x 0-portPhase (η/n) (L*n)*x (L*n)+
      (((η/n:ℝ):ℂ)*Complex.I)*(∫ t in Ioc 0 (L*n),portPhase (η/n) t*x t))‖≤
      ((2+L)*K)*((1+|η|)/n) := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have a := (norm_sub_le (x 0) (portPhase (η/n) (L*n)*x (L*n))).trans
    (add_le_add (bx 0 le_rfl) (by simpa [port_phase_unit] using bx (L*n) (by positivity) :
      ‖portPhase (η/n) (L*n)*x (L*n)‖≤K))
  have b : ‖∫ t in Ioc 0 (L*n),portPhase (η/n) t*x t‖≤L*n*K := by
    refine (force_phase_mass x _ _).trans ?_
    have j : (∫ t in Ioc 0 (L*n),‖x t‖)≤∫ _t in Ioc (0:ℝ) (L*n),K :=
      integral_mono_ae cx.norm.integrableOn_Ioc (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => bx t ht.1.le)
    simpa only [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0≤L*(n:ℝ)),smul_eq_mul] using j
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a le_rfl))
    (by positivity : 0≤(n:ℝ)⁻¹)).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left b (by positivity))) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hl hk,mul_nonneg (abs_nonneg η) hk]

end
end SlabHeat3D
