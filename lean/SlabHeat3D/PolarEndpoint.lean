import SlabHeat3D.PolarWickBalance
import SlabHeat3D.ClockTesting
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "Quad" => J → J → ℂ

local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs W
local notation "F" => hartreePerturbation (hartreeProfile n M p zero_le_one he s)
local notation "Z" => (fun (a : Fin 2 → J) (x : Ph) => (energyAppell W ρ a x:ℂ))
local notation "D" => energyDriftMatrix W
local notation "P" => truePair (n:=n) (M:=M) ν 1 e

open scoped ContDiff
local notation "G" => gibbs n M ν 1 e
include p he

theorem polar_endpoint_power (hn : 0<n) (t : ℝ) {f : Ph → ℂ} (u : MemLp f 2 G) :
    ‖P f t/(V:ℂ)‖≤Real.sqrt (1/((n:ℝ)+1))*Real.sqrt (testPower ν 1 e f) := by
  have a := normalized_pair_power p zero_le_one he hn t (u.toLp _)
  have b : P (u.toLp _) t=P f t := by
    apply integral_congr_ae
    filter_upwards [(momentumReverse_gibbs (n:=n) (M:=M) ν 1 e).quasiMeasurePreserving.ae
      u.coeFn_toLp] with x hx
    rw [hx]
  have q : testPower ν 1 e (u.toLp _)=testPower ν 1 e f := by
    unfold testPower
    congr 1
    apply integral_congr_ae
    filter_upwards [u.coeFn_toLp] with x hx
    rw [hx]
  rw [←test_power_lp,q,b,Complex.real_smul,Complex.ofReal_inv,←div_eq_inv_mul] at a
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt a).trans_eq ?_)
  rw [div_eq_mul_inv,mul_comm,Real.sqrt_mul (by positivity),one_div]

theorem polar_endpoint_center (hn : 0<n) {t : ℝ} (ht : 0≤t) (K : ComplexSlots J 2) :
    P (energyAppellTensor W ρ K) t=P (energyAppellTensor W G K) t := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one he
  let z := ∑ a : Fin 2 → J,
    (((∫ y,energyChart W y (a 0)*energyChart W y (a 1) ∂G) -
      (if a 0=a 1 then 1 else 0):ℝ):ℂ)*K a
  have eq : energyAppellTensor W ρ K=energyAppellTensor W G K+(fun _ => z) := by
    funext x
    simp only [Pi.add_apply,energyAppellTensor,z,←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [harmonic_two_chart p zero_le_one he s,energyAppell,
      two_label_centered _ _ (fun j => return_chart_zero W ν e (a j))]
    simp only [Complex.ofReal_sub]
    ring
  have m : (∫ x : Ph,trueSource ν 1 e t x ∂G)=0 := by
    have k := reversed_real_pair (M:=M) p zero_le_one he hn
      (measurable_const (a:=(1:ℝ))) (memLp_const _) ht
    simp only [mul_one,microPair,preparedLaw] at k
    rw [k,integral_fun_fst (fun x : Ph => sigma x.2),return_sigma_mean p he,smul_zero]
  rw [eq]
  simp only [truePair,Pi.add_apply,mul_add]
  rw [integral_add (true_pair_integrable p zero_le_one he hn (energy_tensor_growth W G K) t)
    (true_pair_integrable p zero_le_one he hn (Function.HasTemperateGrowth.const z) t),
    integral_mul_const,integral_complex_ofReal,m,Complex.ofReal_zero,zero_mul,add_zero]

end
end SlabHeat3D
