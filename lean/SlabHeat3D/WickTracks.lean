import SlabHeat3D.FieldMoments
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

open ProbabilityTheory
local notation "P" => LagPoint n M

/-- Same-track and same-order double bubbles, followed by the three cycles.
The omitted cross pairs a with d and b with c. -/
def remainingCovariances {α : Type*} (K : α → α → ℝ) (a b c d : α) :=
  let r := K a b
  let s := K a c
  let t := K b c
  let u := K a d
  let v := K b d
  let w := K c d
  4*(r^2*w^2+s^2*v^2)+16*(r*s*v*w+r*t*u*w+s*t*u*v)

theorem crossing_difference {α : Type*} (K : α → α → ℝ) (a b c d : α) :
    fourCovariances K a b c d-remainingCovariances K a b c d=
      4*(K a d)^2*(K b c)^2 := by
  unfold fourCovariances GaussianReadings.squareMoment remainingCovariances
  ring

def chainWeight (V : VType) (w : PairIndex n M) (z : FiveTimes) :=
  let (i,k,j,l,p,o) := w
  bathParity p*bathParity o*orderedChain V z.1 z.2.1 z.2.2.1 i j p o*
    orderedChain V z.1 z.2.2.2.1 z.2.2.2.2 k l p o

def pairedTerm (V : VType) (K : P → P → P → P → ℝ) (w : PairIndex n M) (z : FiveTimes) :=
  let (i,k,j,l,_,_) := w
  chainWeight V w z*K (z.2.1,i) (z.2.2.1,j) (z.2.2.2.1,k) (z.2.2.2.2,l)

def pairedGraph (V : VType) (ε : ℝ) (K : P → P → P → P → ℝ) (u : ℝ) :=
  ((3*ε)^2)^2/(2*(M:ℝ)^2) * ∑ w : PairIndex n M,
    ∫ p in trackDomain u, pairedTerm V K w (u,p)

theorem chain_continuous (V : VType) (w : PairIndex n M) : Continuous (chainWeight V w) := by
  obtain ⟨i,k,j,l,p,o⟩ := w
  have q (i j : I) {f : FiveTimes → ℝ} (h : Continuous f) :
      Continuous fun z => qpLeg V (f z) i j := (qp_continuous V i j).comp h
  have v (i j : I) {f : FiveTimes → ℝ} (h : Continuous f) :
      Continuous fun z => ppLeg V (f z) i j := (pp_continuous V i j).comp h
  unfold chainWeight orderedChain
  fun_prop (disch := aesop)

theorem paired_continuous (V : VType) (w : PairIndex n M) :
    Continuous (pairedTerm V (fourCovariances (lagKernel V)) w) ∧
    Continuous (pairedTerm V (remainingCovariances (lagKernel V)) w) := by
  obtain ⟨i,k,j,l,p,o⟩ := w
  have h := chain_continuous V (i,k,j,l,p,o)
  have b (i j : I) {f : FiveTimes → ℝ} (a : Continuous f) :
      Continuous fun z => lagCov V (f z) i j := (lag_continuous V i j).comp a
  unfold pairedTerm fourCovariances remainingCovariances GaussianReadings.squareMoment lagKernel
  constructor <;> apply h.mul <;> dsimp only <;> fun_prop (disch := aesop)

theorem paired_difference (V : VType) (w : PairIndex n M) (u : ℝ) (z : FourTimes) :
    pairedTerm V (fourCovariances (lagKernel V)) w (u,z)-
      pairedTerm V (remainingCovariances (lagKernel V)) w (u,z)=
        4*orderedTerm V w u z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨i,k,j,l,p,o⟩ := w
  simp only [pairedTerm,←mul_sub,crossing_difference,chainWeight,lagKernel,orderedTerm]
  ring


end
end SlabHeat3D
