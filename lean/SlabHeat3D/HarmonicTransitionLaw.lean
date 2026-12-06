import SlabHeat3D.ReferenceEnergyPath
import SlabHeat3D.ReferenceNormalBlock
import SlabHeat3D.NormalLabelMoments
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}

theorem noise_energy_pair (ht : 0≤t) (a b : J) :
    (∫ w,noiseEnergyLeg U t a w*noiseEnergyLeg U t b w ∂bathLaw M)=
      2*∫ r in (0:ℝ)..t,readPorts (oneCoefficientFlow U r (Pi.single a 1)) ⬝ᵥ
        readPorts (oneCoefficientFlow U r (Pi.single b 1)) := by
  rw [noiseEnergyLeg,noiseEnergyLeg,terminal_noise_pair ht]
  simp_rw [response_port]
  let f := fun r => readPorts (oneCoefficientFlow U r (Pi.single a 1)) ⬝ᵥ
    readPorts (oneCoefficientFlow U r (Pi.single b 1))
  exact congrArg ((2:ℝ)*·) (by
    simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left f t (a:=0) (b:=t))

variable {α : Type*} [Fintype α]

theorem free_energy_block (t : ℝ) (a : α → J) :
    NormalBlock ρ (fun i => freeEnergyLeg U t (a i)) :=
  reference_normal_block hν hg he hs (fun i => oneCoefficientFlow U t (Pi.single (a i) 1))

theorem noise_energy_block (V : Mat) (ht : 0≤t) (a : α → J) :
    NormalBlock (bathLaw M) (fun i => noiseEnergyLeg V t (a i)) :=
  terminal_noise_block ht (fun i => energyResponse V t (a i))

/-- Dual dissipation restores the full Gaussian covariance, also for
mixed position and momentum labels. -/
theorem harmonic_transition_moments (ht : 0≤t) (a : α → J) :
    labelMoment ((ρ).prod (bathLaw M))
      (addedLabels (fun i => freeEnergyLeg U t (a i)) (fun i => noiseEnergyLeg U t (a i)))=
    labelMoment ρ (fun i x => energyChart U x (a i)) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have f := free_energy_block hν hg he hs t a
  have g := noise_energy_block U ht a
  apply (f.independent_sum g).equal_moments (chart_normal_block hν hg he hs a)
  intro i j
  rw [f.independent_pair g,chart_normal_pair hν hg he hs,noise_energy_pair hν hg he hs ht]
  unfold freeEnergyLeg
  rw [reference_normal_pair hν hg he hs]
  exact (dual_pair_balance hν hg he hs _ _ t).symm

end
end SlabHeat3D
