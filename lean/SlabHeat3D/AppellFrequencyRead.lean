import SlabHeat3D.TerminalCancellation
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε

local notation "P" => truePair (n:=n) (M:=M) ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

include hν hg he hn in
theorem appell_pair_coordinates (B : Mat) (x : ComplexSlots J k) (t : ℝ) :
    P (energyAppellTensor B γ x) t=
      ∑ v,P (fun y => (energyAppell B γ v y:ℂ)) t*x v := by
  have i (v : Fin k → J) := true_pair_integrable hν hg he hn
    (Complex.ofRealCLM.hasTemperateGrowth.comp (energy_appell_growth B γ v)) t
  simp only [truePair,energyAppellTensor,mul_sum,←mul_assoc,←integral_mul_const]
  exact integral_finset_sum _ fun v _ => (i v).mul_const _

variable {b : ℝ → ℂ}

include hν hg he hn in
/-- Integrability for the actual left side of (181). Expand only at
fixed size. The extra time in the full source is also nonnegative. -/
theorem late_appell_read (ht : 0≤T) (B : Mat) {x : ℝ → ComplexSlots J k}
    (h : ∀ v,LatePhaseZero b n T (fun η => x η v)) :
    LatePhaseZero b n T (fun η => sourceRead ν g ε T (η/n) (energyAppellTensor B γ (x η))) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  let p := fun (v : Fin k → J) => P (fun y => (energyAppell B γ v y:ℂ))
  have cp (v) : Continuous (p v) := (reversed_trace hν hg he hn
    (temperate_complex_mem hν hg he (Complex.ofRealCLM.hasTemperateGrowth.comp
      (energy_appell_growth B γ v))) 0).1
  have ip (v) : Integrable (p v) m := ((cp v).intervalIntegrable (μ:=volume) 0 T).1
  have pos : ∀ᵐ t ∂m,0≤t := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1.le
  let a := fun v (η : ℝ) => (∫ t,portPhase (η/n) t*p v t ∂m)*x η v
  have q (v) : LatePhaseZero b n T (a v) := (h v).delay pos (ip v)
  have eq (η : ℝ) : sourceRead ν g ε T (η/n) (energyAppellTensor B γ (x η))=
      (V:ℂ)⁻¹*∑ v,a v η := by
    rw [source_read_time hν hg he hn _ ht (temperate_complex_mem hν hg he
      (energy_tensor_growth _ _ _)),intervalIntegral.integral_of_le ht,div_eq_inv_mul]
    congr 1
    simp only [appell_pair_coordinates hν hg he hn,mul_sum,←mul_assoc,a,←integral_mul_const]
    apply integral_finset_sum
    intro v _
    exact (((phase_cont (η/n)).mul (cp v)).intervalIntegrable (μ:=volume) 0 T).1.mul_const _
  simp_rw [eq]
  exact (late_phase_sum univ a (fun v _ => q v)).scale _

include hn in
theorem appell_start_integrable (ht : 0≤T) (R : ℕ → ℝ) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    {K : ℝ → ComplexSlots J 2} (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) :
    Integrable (fun η => b η*appellStart hν hg he (η/n) hs R w (K η) T) :=
  (late_appell_read hν hg he hn ht U (late_raise U⁻¹ (late_iterates U R hw h 1))).integrable

end
end SlabHeat3D
