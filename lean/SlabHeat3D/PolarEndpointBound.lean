import SlabHeat3D.PolarEndpoint
import SlabHeat3D.SpatialDistance
import SlabHeat3D.ShortReadHS
import SlabHeat3D.PairMatrixBounds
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

local notation "G" => gibbs n M ν 1 e

def polarSize (ν K : ℝ) :=
  Real.sqrt (returnGramCost ν*2)*(‖(1/2:ℂ)‖*(Real.sqrt 2*K))

private theorem trial_power {A : Mat} {K : ℝ} (kp : 0≤K) (h : PairBound A K) :
    Real.sqrt (testPower ν 1 e (energyAppellTensor W G (halfSlots A)))≤polarSize ν K := by
  have a := spatial_distance A 0 (δ:=K/2) (by positivity)
    (fun v => by rw [sub_zero,show 2*(K/2)=K by ring]; exact matrix_pair_action kp h v)
  rw [show 2*(K/2)=K by ring,hs_distance_formula] at a
  change (Real.sqrt V)⁻¹*rowHS (A-(0:Mat))≤_ at a
  rw [sub_zero] at a
  have b : 0≤returnGramCost ν := (Real.exp_pos _).le
  refine (Real.sqrt_le_sqrt (return_quadratic_power p he s (halfSlots A))).trans ?_
  rw [←mul_assoc (returnGramCost ν),Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _),short_half_size]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (norm_nonneg _))
    (Real.sqrt_nonneg _)

theorem polar_balance_cost (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ)
    {A : Mat} {K : ℝ} (kp : 0≤K) (h : PairBound A K) :
    let r := sourceRead (n:=n) (M:=M) ν 1 e (B*n) ξ
    ‖r (fourthWick W (polarDriftAction (complexStiffness D) A))+
      (e:ℂ)*r (F (fourthWick W A))‖≤
      2*(Real.sqrt (1/((n:ℝ)+1))*polarSize ν K)+‖ξ‖*(Real.sqrt B*polarSize ν K) := by
  intro r
  have ht : 0≤B*n := by positivity
  have b := trial_power p he s kp h
  have u := temperate_complex_mem p zero_le_one he (energy_tensor_growth W G (halfSlots A))
  have q (t : ℝ) (v : 0≤t) :
      ‖P (fourthWick W A) t/(V:ℂ)‖≤Real.sqrt (1/((n:ℝ)+1))*polarSize ν K := by
    rw [fourthWick,polar_endpoint_center p he s hn v]
    exact (polar_endpoint_power p he hn t u).trans
      (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _))
  have y : ‖r (fourthWick W A)‖≤Real.sqrt B*polarSize ν K := by
    dsimp only [r,fourthWick]
    rw [return_change_center p he s hn ht]
    have a : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
      Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
    exact (source_read_bound p zero_le_one he hn ξ ht u).trans
      (mul_le_mul a b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have eq := polar_wick_balance p he s hn ht ξ A
  dsimp only at eq
  dsimp only [r]
  rw [eq,sub_add_cancel,sub_div,mul_div_assoc,two_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ (q 0 le_rfl))) ?_
  · rw [norm_mul,port_phase_unit,one_mul]
    exact q _ ht
  · rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left y (norm_nonneg _)

end
end SlabHeat3D
