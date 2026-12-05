import SlabHeat3D.ReferenceEnergyPath
import SlabHeat3D.ReferenceNormalBlock
import SlabHeat3D.NormalLabelMoments
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}

/-- Multilinearity of the normalized generating coefficients in every
label, including repeated coordinates and the reciprocal moments. -/
theorem free_wick_expansion (t : ℝ) (a : Fin k → J) (x : Ph) :
    appellCoefficient ρ (fun i => freeEnergyLeg U t (a i)) univ x=
      ∑ b,tensorEntry (coefficientEntry U t) b a*energyAppell U ρ b x := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  let F := fun (s : Fin k → Option J) (i : Fin k) (y : Ph) =>
    (s i).elim (freeEnergyLeg U t (a i) y) (energyChart U y)
  have h (s : Fin k → Option J) : NormalBlock ρ (F s) := by
    let v := fun i => (s i).elim (oneCoefficientFlow U t (Pi.single (a i) 1))
      (fun j => Pi.single j (1:ℝ))
    have e : F s=fun i y => v i ⬝ᵥ energyChart U y := by
      funext i y
      unfold F v
      cases s i <;> simp [freeEnergyLeg]
    rw [e]
    exact reference_normal_block hν hg he hs v
  apply expand_slots (fun i j => coefficientEntry U t j (a i))
    (fun s => appellCoefficient ρ (F s) univ x)
  intro i s u hs' hu away
  apply appell_one_label (F s) (fun j => F (u j)) (i:=i)
    (c:=fun j => coefficientEntry U t j (a i)) _ _ ρ _ _ (mem_univ i)
  · intro y
    simp only [F,hs',hu,Option.elim_none,Option.elim_some]
    rfl
  · intro r hr j
    simp only [F,away r hr j]
  · exact fun j => (h (u j)).label_integrable

end
end SlabHeat3D
