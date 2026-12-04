import SlabHeat3D.GeneratorRead
import SlabHeat3D.EndpointCost
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "K" => clockPair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn
local notation "H" => Lp ℂ 2 G
local notation "Y" => sourceVector (M:=M) hν hg he hn
local notation "L" => sourceFunctional (M:=M) hν hg he hn
local notation "S" => (fun x : Phase n M => sigma (Prod.snd x))
local notation "gen" => generator ν g ε 0
open Function
local notation "F" => clockFunctional (M:=M) hν hg he hn
local notation "N" => (n:ℝ)
local notation "U" => unitRead (M:=M) hν hg he hn

theorem generator_endpoint_bound {B : ℝ} (hb : 0≤B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    ‖∫ r in (0:ℝ)..B, K B (W r) r‖^2 ≤
      3*(B*((∫ r in (0:ℝ)..B, ‖D r‖^2)/V)+‖Z B‖^2/V+‖Z 0‖^2/V)/(N+1) := by
  rw [generator_read hν hg he hn hb z d w dz p]
  have c := unit_read_cont hν hg he hn d
  have e := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((c.norm.pow 2).intervalIntegrable_of_Icc hb)
    ((((d.norm.pow 2).div_const V).div_const (N+1)).intervalIntegrable_of_Icc hb)
    (fun r _ => unit_read_power hν hg he hn B r (D r))
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div] at e
  have a := (interval_square_bound hb c).trans (mul_le_mul_of_nonneg_left e hb)
  refine (three_term_square _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add a (unit_read_power hν hg he hn B B (Z B)))
      (unit_read_power hν hg he hn B 0 (Z 0))) (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
  ring

/-- Time energy in the original volume normalization. -/
def timeEnergy (n M : ℕ) {E : Type*} [Norm E] (B : ℝ) (Z : ℝ → E) : ℝ :=
  (∫ r in (0:ℝ)..B, ‖Z r‖^2)/slabVolume n M

theorem generator_h1_bound {B : ℝ} (hb : 0<B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    ‖∫ r in (0:ℝ)..B, K B (W r) r‖^2 ≤
      3*(B*timeEnergy n M B D+
        2*((2*timeEnergy n M B Z+2*B^2*timeEnergy n M B D)/B))/(N+1) := by
  have e {t : ℝ} (ht : t ∈ Icc 0 B) :
      ‖Z t‖^2/V ≤ (2*timeEnergy n M B Z+2*B^2*timeEnergy n M B D)/B := by
    apply (le_div_iff₀ hb).mpr
    have a := div_le_div_of_nonneg_right (endpoint_cost hb.le z d dz ht)
      (slab_volume_pos (n:=n) (M:=M)).le
    unfold timeEnergy
    convert a using 1 <;> ring
  apply (generator_endpoint_bound hν hg he hn hb.le z d w dz p).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [add_assoc,two_mul ((2*timeEnergy n M B Z+2*B^2*timeEnergy n M B D)/B)]
  exact add_le_add le_rfl (add_le_add (e ⟨hb.le,le_rfl⟩) (e ⟨le_rfl,hb.le⟩))


end
end SlabHeat3D
