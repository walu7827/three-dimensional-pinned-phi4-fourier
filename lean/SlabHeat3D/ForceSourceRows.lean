import SlabHeat3D.ForceSourceColumns
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

def forceOutgoing (U : Root) (A : Quad) (t : ℝ) (i j : I) :=
  ∑ b,A (.inr i) b*(oneCoefficientFlow U t (e b) (.inr j):ℂ)

def forceMixedGap (U : Root) (ν ε : ℝ) (A : Quad) (t : ℝ) (i : I) :=
  let p := energyTestRow U (siteTestRow i)
  ∑ b,A (.inr i) b*(forceGap U ν ε (oneCoefficientFlow U t p) (oneCoefficientFlow U t (e b)):ℂ)

/-- The three contributions left after the two true momentum integrations.
The harmonic internal pair is exactly the d_F estimated before (114). -/
theorem force_row_contraction {A : Quad} (sym : ∀ a b,A a b=A b a) (t : ℝ) (i j : I) :
    let a := (qpLeg W t i j:ℂ)
    let p := S t (qrow i)
    let d := forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i
    (∑ b,A (.inr i) b*(forceColumn W ν ε t (qrow i) (e b) j:ℂ))=
      a^2*(d+forceMixedGap W ν ε A t i)+
      a*forceOutgoing W A t i j*(forceGap W ν ε p p:ℂ) := by
  have q : energyPositionRow W⁻¹ i=qrow i := by
    funext b
    dsimp only
    rw [position_row_entries]
    cases b <;> rfl
  have h : forcePair A (prow i) (qrow i)=∑ b,A (.inr i) b*(qrow i b:ℂ) := by
    simp [forcePair,cPair,Pi.single_apply,apply_ite,ite_mul]
  dsimp only
  rw [force_diagonal_read hν he hs sym,h,qp_dual,q]
  simp only [forceMixedGap,forceOutgoing,forceColumn,dotProduct_single,mul_one,
    ←sum_add_distrib,mul_sum,sum_mul]
  exact sum_congr rfl fun b _ => by push_cast; ring

theorem force_source_rows {A : Quad} (sym : ∀ a b,A a b=A b a)
    {t : ℝ} (ht : 0≤t) :
    let F := energyAppellTensor W ρ (halfSlots A)
    harmonicSourcePair ν ε W (hartreePerturbation C F) t=
      (-3/(V:ℂ))*∑ o : BathPort M,faceSign o*∑ i : I,
        let a := (qpLeg W t i (heatSite o):ℂ)
        let p := S t (qrow i)
        a^2*(forceDiagonal W F i+forceMixedGap W ν ε A t i)+
          a*forceOutgoing W A t i (heatSite o)*(forceGap W ν ε p p:ℂ) := by
  dsimp only
  rw [force_source_columns hν he hs sym ht]
  simp_rw [force_row_contraction hν he hs sym]

end
end SlabHeat3D
