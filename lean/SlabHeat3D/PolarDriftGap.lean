import SlabHeat3D.PolarDriftGrid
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

open private friction_distance from SlabHeat3D.ShortBoundary

def polarDriftCost (ν ε : ℝ) (n : ℕ) :=
  Real.sqrt 2*((3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)))/ν)+2*Real.sqrt (1/((n:ℝ)+1))

/-- Both root blocks are charged, as well as the actual end damping. -/
theorem polar_drift_gap (p : 0<ν) {ε : ℝ} (he : 0≤ε) (s : 3*ε<ν^4) :
    hsDistance (polarPeriodic (n:=n) (M:=M) ν)
      (complexStiffness (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one he s)))≤
      polarDriftCost ν ε n := by
  let U := hartreeEnergyRoot n M p zero_le_one he s
  let B := bareRoot ν n M
  let D := fun A : Matrix I I ℝ => (fromBlocks 0 A (-A) 0 : Matrix J J ℝ)
  have e : polarPeriodic ν=complexStiffness (D B) := by
    ext i j
    cases i <;> cases j <;> simp [polarPeriodic,D,B,complexStiffness]
  rw [e]
  refine (hs_distance_triangle _ (complexStiffness (D U)) _).trans (add_le_add ?_ ?_)
  · rw [short_distance_symm,real_hs_formula]
    have a : legMass (fun z : J × J => D U z.1 z.2-D B z.1 z.2)=2*rootMass (U-B) := by
      have r (x y : ℝ) : (-x+y)^2=(x-y)^2 := by ring
      simp [legMass,Fintype.sum_prod_type,Fintype.sum_sum_type,D,r,rootMass,two_mul]
    rw [legLength,a,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (physical_root_bound p he s) (Real.sqrt_nonneg _)
  · have b := friction_distance (n:=n) (M:=M) U
    rw [real_hs_formula] at b ⊢
    simpa [legLength,legMass,Fintype.sum_prod_type,Fintype.sum_sum_type,
      D,energyDriftMatrix,shortDrift,U] using b

theorem polar_drift_cost_limit {ε : ℕ → ℝ} (h : Tendsto ε atTop (𝓝 0)) (ν : ℝ) :
    Tendsto (fun n => polarDriftCost ν (ε n) n) atTop (𝓝 0) := by
  have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt).const_mul 2
  have v := (((((h.const_mul 3).mul_const (1/ν^2)).add t).div_const ν).const_mul (Real.sqrt 2)).add t
  simp only [Real.sqrt_zero,mul_zero,zero_mul,zero_add,zero_div] at v
  exact v

end
end SlabHeat3D
