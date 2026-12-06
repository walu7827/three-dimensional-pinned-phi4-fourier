import SlabHeat3D.ResponseClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "G" => gibbs n M ν 1 e
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

private def slotRead (u : N → ℂ) (a : Fin 2 → J) : H →L[ℂ] ℂ where
  toFun f := halfSlots (responseMatrix u f) a
  map_add' := by intro f g; simp [halfSlots,mul_add]
  map_smul' := by intro z f; simp [halfSlots,mul_left_comm]
  cont := by
    have c := (packetMapL2 (M:=M) u).continuous.comp bareFrameClass.continuous
    exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : J × J => ℂ) (a 0,a 1)).comp c)

local notation "A" => (fun (a : Fin 2 → J) (x : Ph) => (energyAppell W (referenceGibbs W) a x:ℂ))

/-- Finite board formula for the derivative as an entire functional.
The coefficients are continuous by the true semigroup. -/
def responseRateDual (u : N → ℂ) (b : ℝ) : H →L[ℂ] ℂ :=
  ∑ a,responseRate ν e ℓ (A a) b • slotRead u a

private theorem label_mem (a : Fin 2 → J) : MemLp (A a) 2 G :=
  temperate_complex_mem p zero_le_one he
    (Complex.ofRealCLM.hasTemperateGrowth.comp (energy_appell_growth W (referenceGibbs W) a))

include hn
theorem response_rate_dual_cont (u : N → ℂ) :
    Continuous (responseRateDual (M:=M) (ℓ:=ℓ) p he s u) :=
  continuous_finset_sum _ fun a _ =>
    (response_rate_cont p he hn (label_mem p he s a)).smul continuous_const

theorem response_rate_dual_apply (u : N → ℂ) (b : ℝ) (f : H) :
    responseRateDual (M:=M) (ℓ:=ℓ) p he s u b f=
      responseRate ν e ℓ (fourthWick W (responseMatrix u f)) b := by
  let t := (n:ℝ)/ℓ*b
  let c := halfSlots (responseMatrix (M:=M) u f)
  have m := (true_source_l2 (M:=M) p zero_le_one he hn t).ofReal (K:=ℂ)
  have i (a) : Integrable (fun x => (trueSource ν 1 e t x:ℂ)*
      (A a (momentumReverse x)*c a)) G := by
    simp only [←mul_assoc]
    exact (m.integrable_mul ((label_mem p he s a).comp_measurePreserving
      (momentumReverse_gibbs ν 1 e))).mul_const _
  have h : truePair ν 1 e (fourthWick W (responseMatrix u f)) t=
      ∑ a,truePair ν 1 e (A a) t*c a := by
    unfold truePair fourthWick energyAppellTensor
    simp_rw [mul_sum]
    rw [integral_finset_sum _ (fun a _ => i a)]
    simp only [←mul_assoc,integral_mul_const]
  simp only [responseRateDual,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,responseRate]
  rw [h,Finset.sum_div,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  change (((n:ℝ)/ℓ) • (truePair ν 1 e (A a) t/(V:ℂ)))*c a=_
  rw [smul_mul_assoc,div_mul_eq_mul_div]

end
end SlabHeat3D
