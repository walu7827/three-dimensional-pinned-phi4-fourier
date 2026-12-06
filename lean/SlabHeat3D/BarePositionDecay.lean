import SlabHeat3D.BarePolarRows
import SlabHeat3D.BareWeightedKernel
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

/-- At the initial end only the position coordinate survives. The reversed
frequency is even, and summing both polarizations reverses the time sign. -/
theorem bare_position_link (hν : 0<ν) (X t : ℝ) (k : SlabWave) :
    shiftLink (barePositionSide ν 0) (barePositionSide ν t) (X,k)=
      (bareWeightedLeg ν t true k+bareWeightedLeg ν t false k)/2 := by
  unfold shiftLink
  simp only [bare_position_zero_row hν,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have e (s : Bool) : energyPolar s false*conj (energyPolar s false)=(1:ℂ)/2 := by
    have q : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
      exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
    simp only [energyPolar,Bool.false_eq_true,if_false,map_div₀,map_one,Complex.conj_ofReal,
      div_mul_div_comm,q,one_mul]
  have r (s : Bool) : Complex.exp (lineRate (bareFrequency ν (X,k)) s*t)=legPhase ν t (!s) k := by
    unfold legPhase lineRate
    rw [show bareFrequency ν (X,k)=bareFrequency ν (0,k) from rfl]
    cases s <;> simp [waveSign] <;> ring_nf
  simp only [barePositionSide,bare_position_polar hν,reverse_frequency,barePolarFlow,polarSymbol,
    inverseScale,Bool.false_eq_true,if_false,Fintype.sum_bool,mul_assoc,e,r,Bool.not_true,Bool.not_false,bareWeightedLeg]
  rw [show bareFrequency ν (X,k)=bareFrequency ν (0,k) from rfl]
  ring

theorem bare_position_decay (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0≤t → ∀ X h,dispersionWeight t*
      ‖localCoefficient (shiftLink (barePositionSide ν 0) (barePositionSide ν t)) X h‖≤C := by
  obtain ⟨C,p,a⟩ := bare_weighted_decay hν
  refine ⟨C,p,fun t ht X h => ?_⟩
  let f := fun s k => bareWeightedLeg ν t s k*conj (stepWave h k)
  have i (s) : Integrable (f s) waveLaw := by
    have c := bare_weighted_cont hν t s
    exact (show Continuous (f s) by unfold f stepWave; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : localCoefficient (shiftLink (barePositionSide ν 0) (barePositionSide ν t)) X h=
      ((∫ k,f true k ∂waveLaw)+(∫ k,f false k ∂waveLaw))/2 := by
    rw [←integral_add (i true) (i false),←integral_div,localCoefficient]
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by dsimp only [f]; rw [bare_position_link hν]; ring
  rw [e,norm_div,Complex.norm_ofNat]
  have b := mul_le_mul_of_nonneg_left
    (norm_add_le (∫ k,f true k ∂waveLaw) (∫ k,f false k ∂waveLaw)) (dispersion_weight_pos ht).le
  dsimp only [f] at b ⊢
  linarith only [b,a t ht true h,a t ht false h]

end
end SlabHeat3D
