import SlabHeat3D.PreparedParts
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

local notation "W" => WindowControl (n:=n) (M:=M) ν g ε T
local notation "μ₀" => preparedLaw n M ν g ε

def pairedVariation (ν g ε t : ℝ) (d b : I) (z : Ω) :=
  momentumJ ν g ε t d b z^2+terminalP ν g ε t d z*momentumZ ν g ε t d b z

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem variation_pair_control (t : H) (d b : I) : W (pairedVariation ν g ε t d b) :=
  (first_momentum_control hν hg he t d b).sq.add
    ((terminal_control hν hg he t d).mul (second_momentum_control hν hg he t d b))

theorem score_square_integrable (t : H) (d b : I) :
    Integrable (fun z => initialScore b z*terminalP ν g ε t d z^2) μ₀ :=
  ((score_control hν hg he b).mul (terminal_control hν hg he t d).sq).integrable hν hg he

theorem momentum_pair (t : H) (d b : I) :
    (∫ z, initialScore b z*terminalP ν g ε t d z^2 ∂μ₀)=
      2*(∫ z, pairedVariation ν g ε t d b z ∂μ₀) := by
  let f := terminalP ν g ε t d
  have c (w) : ContDiff ℝ ∞ (fun x => f (x,w)) := momentum_read_smooth hν hg he t w d
  have a : W f := terminal_control hν hg he t d
  have j : W (sampleD b f) := first_momentum_control hν hg he t d b
  have d1 : W (sampleD b (fun z => f z^2)) := by
    rw [show (fun z => f z^2)=(fun z => f z*f z) from funext (fun _ => pow_two _),sample_product b c c]
    exact (a.mul j).add (a.mul j)
  have d2 : W (sampleD b (sampleD b (fun z => f z^2))) := by
    rw [sample_square_second b c]
    exact (WindowControl.const 2).mul (variation_pair_control hν hg he t d b)
  have e := prepared_twice hν hg he b (fun w => (c w).pow 2) a.sq d1 d2
  rw [sample_square_second b c,integral_const_mul] at e
  exact e.symm

/-- Both pieces are separately integrable, including the signed curvature term. -/
theorem variation_moments {t : ℝ} (ht : 0≤t) (d b : I) :
    Integrable (fun z => momentumJ ν g ε t d b z^2) μ₀ ∧
    Integrable (fun z => terminalP ν g ε t d z*momentumZ ν g ε t d b z) μ₀ := by
  let s : Icc (0:ℝ) (t.toNNReal:ℝ) := ⟨t,ht,by simp [Real.coe_toNNReal t ht]⟩
  exact ⟨(first_momentum_control hν hg he s d b).sq.integrable hν hg he,
    ((terminal_control hν hg he s d).mul (second_momentum_control hν hg he s d b)).integrable hν hg he⟩


end
end SlabHeat3D
