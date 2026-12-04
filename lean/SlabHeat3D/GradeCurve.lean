import SlabHeat3D.GeneratorBands
import SlabHeat3D.GradeTerminal
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "T" => trialVector hν hg he
local notation "J" => generatedVector hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)
local notation "F" => sourceFunctional (M:=M) hν hg he hn

/-- A finite complex combination in exact physical degree 2k+4.
The size, real polynomial profiles and time coefficients may vary by level. -/
structure GradeCurve (B : ℝ) (k : ℕ) where
  size : ℕ
  a : Fin size → Ph → ℝ
  degree : ∀ i, Pol (2*k+4) (a i)
  grade : ∀ i, v (degree i).temperate ∈ Q (2*k+2)
  c : Fin size → ℝ → ℂ
  d : Fin size → ℝ → ℂ
  cont : ∀ i, ContinuousOn (c i) (Icc 0 B)
  slope : ∀ i, ContinuousOn (d i) (Icc 0 B)
  deriv : ∀ i r, r ∈ Ioo 0 B → HasDerivAt (c i) (d i r) r
  initial : ∀ i, c i 0=0

variable {B : ℝ} {k : ℕ}
local notation "Wave" => GradeCurve (n:=n) (M:=M) hν hg he B

def layerInput (z : Wave k) (r : ℝ) : H := ∑ i, z.c i r • T (z.degree i).temperate
def layerSlope (z : Wave k) (r : ℝ) : H := ∑ i, z.d i r • T (z.degree i).temperate
def layerOutput (z : Wave k) (r : ℝ) : H := ∑ i, z.c i r • J (z.degree i).temperate
def layerBlock (z : Wave k) (d : ℕ) (r : ℝ) : H :=
  ∑ i, z.c i r • generatorBlock hν hg he d (z.degree i).temperate

def layerDown (z : Wave k) := layerBlock hν hg he z (2*k)
def layerSame (z : Wave k) := layerBlock hν hg he z (2*k+2)
def layerUp (z : Wave k) := layerBlock hν hg he z (2*k+4)

theorem layer_block_cont (z : Wave k) (d : ℕ) :
    ContinuousOn (layerBlock hν hg he z d) (Icc 0 B) :=
  continuousOn_finset_sum univ (fun i _ => (z.cont i).smul continuousOn_const)

theorem layer_initial (z : Wave k) : layerInput hν hg he z 0=0 := by
  simp [layerInput,z.initial]

include hn in
theorem layer_terminal (z : Wave k) (r : ℝ) : F 0 (layerInput hν hg he z r)=0 := by
  rw [layerInput,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_smul,high_trial_terminal hν hg he hn _ (z.grade i),smul_zero]

include hn in
theorem layer_split (z : Wave k) :
    layerOutput hν hg he z=
      layerDown hν hg he z+layerSame hν hg he z+layerUp hν hg he z := by
  funext r
  simp only [layerOutput,layerDown,layerSame,layerUp,layerBlock,Pi.add_apply,
    ←Finset.sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [generator_three_blocks hν hg he hn (z.degree i) (z.grade i),smul_add,smul_add]

theorem layer_up_quartic (z : Wave k) (r : ℝ) :
    layerUp hν hg he z r=(-ε) •
      ∑ i, z.c i r • ι₀ (π₁ (2*k+4) (v (physical_quartic_ascent_degree (z.degree i)).temperate)) := by
  unfold layerUp layerBlock
  rw [Finset.smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [upper_block_quartic hν hg he (z.degree i),smul_comm]

end
end SlabHeat3D
