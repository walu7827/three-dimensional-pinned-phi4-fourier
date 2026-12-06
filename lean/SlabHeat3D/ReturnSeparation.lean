import SlabHeat3D.ReturnDiagonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
open ProbabilityTheory
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- R13 (110) and the first bullet of (115). Subtract precisely the
return of the fourth Wick input. The remaining quadratic projection
has the integrated diagonal from R12 §3. -/
theorem return_separation {A : Quad} (sym : ∀ a b,A a b=A b a) (T ξ : ℝ) :
    let F := energyAppellTensor W ρ (halfSlots A)
    let d := forceDiagonal W F
    let Q := energyAppellTensor W ρ (halfSlots (returnInputMatrix W d))
    let R := ∑ i : I,∑ b : J,(-A (.inr i) b) • (fun x => (returnFourth W (qrow i) (e b) x:ℂ))
    let Z := energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (returnDiagonal W d T ξ)))
    IsHarmonicTwo W (hartreePerturbation C F) Q ∧
      hartreePerturbation C F=R+Q ∧
      duhamelForce W C T ξ F=returnClock W C T ξ R+returnClock W C T ξ Q ∧
      IsHarmonicTwo W (duhamelForce W C T ξ F-returnClock W C T ξ R) Z := by
  intro F d Q R Z
  have f : hartreePerturbation C F-Q=R := return_force_split hν he hs sym
  have a := sub_eq_iff_eq_add.mp f
  have b : Q ∈ phasePolys n M 4 :=
    phase_polys_mono (show 2≤4 by decide) (wick_tensor_mem _ _ _)
  have c : R ∈ phasePolys n M 4 := by
    rw [←f]
    exact Submodule.sub_mem _ (hartree_perturbation_degree _ (wick_tensor_mem _ _ _)) b
  have j : duhamelForce W C T ξ F=returnClock W C T ξ R+returnClock W C T ξ Q := by
    change returnClock W C T ξ (hartreePerturbation C F)=_
    rw [a,return_clock_add hν he hs T ξ c b]
  refine ⟨return_force_projection hν he hs sym,a,j,?_⟩
  rw [j,add_sub_cancel_left]
  exact return_clock_projection hν he hs d T ξ

end
end SlabHeat3D
