import SlabHeat3D.BareVolumeRead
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

def barePolarFlow (ν t : ℝ) (z : PacketPoint) :=
  polarSymbol (fun s => Complex.exp (lineRate (bareFrequency ν z) s*t))

theorem bare_position_polar (hν : 0<ν) (t : ℝ) (z : PacketPoint) (i j : Bool) :
    barePositionSymbol ν t z i j=inverseScale (bareFrequency ν z) i*barePolarFlow ν t z i j := by
  have p := Complex.ofReal_ne_zero.mpr (bare_frequency_pos hν z).ne'
  simp only [barePositionSymbol,Matrix.mul_apply,bareSymbol,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,lineSymbol,barePolarFlow]
  cases j <;> simp [inverseScale,p,mul_assoc]

theorem bare_flow_polar (hν : 0<ν) (t : ℝ) (z : PacketPoint) (i j : Bool) :
    bareFlowSymbol ν t z i j=barePolarFlow ν t z i j := by
  have p := Complex.ofReal_ne_zero.mpr (bare_frequency_pos hν z).ne'
  simp only [bareFlowSymbol,Matrix.mul_apply,bareSymbol,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,bare_position_polar hν]
  cases i <;> simp [inverseScale,p]

theorem bare_position_zero_row (hν : 0<ν) (z : PacketPoint) (j : Bool) :
    barePositionSide ν 0 z j=if false=j then (bareFrequency ν z:ℂ)⁻¹ else 0 := by
  simp only [barePositionSide,bare_position_polar hν,barePolarFlow,polarSymbol,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    one_mul,polar_pair,inverseScale,Bool.false_eq_true,if_false,mul_ite,mul_one]

theorem bare_polar_bound (s a : Bool) : ‖energyPolar s a‖≤1 := by
  have b : 1≤Real.sqrt 2 := by norm_num
  cases s <;> cases a <;> simp [energyPolar,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_le_one_of_one_le₀ b]

theorem bare_rotation_unit (ν t : ℝ) (z : PacketPoint) (i j : Bool) :
    ‖barePolarFlow ν t z i j‖≤2 := by
  have e (s : Bool) : ‖Complex.exp (lineRate (bareFrequency ν z) s*t)‖=1 := by
    simp [Complex.norm_exp,lineRate,Complex.mul_re,Complex.mul_im]
  unfold barePolarFlow polarSymbol
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Bool,(1:ℝ) := by
      apply sum_le_sum
      intro s _
      rw [norm_mul,norm_mul,Complex.norm_conj,e,one_mul]
      exact mul_le_one₀ (bare_polar_bound s i) (norm_nonneg _) (bare_polar_bound s j)
    _ = 2 := by norm_num

end
end SlabHeat3D
