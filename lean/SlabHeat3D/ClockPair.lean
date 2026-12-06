import SlabHeat3D.ReversedTrace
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

def slabVolume (n M : ℕ) := ((n:ℝ)+1)*area M

def testPower (ν g ε : ℝ) (f : Phase n M → ℂ) :=
  (∫ x, ‖f x‖^2 ∂gibbs n M ν g ε)/slabVolume n M

def clockPair (ν g ε B : ℝ) (f : Phase n M → ℂ) (r : ℝ) :=
  ((n:ℝ)/slabVolume n M) • truePair ν g ε f ((n:ℝ)*(B-r))

theorem slab_volume_pos : 0<slabVolume n M := by
  have := NeZero.pos M
  unfold slabVolume area
  positivity

local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "K" => clockPair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem clock_pair_square {f : Phase n M → ℂ} (hf : MemLp f 2 G) {B : ℝ} (hb : 0≤B) :
    Continuous (K B f) ∧
    (∫ r in (0:ℝ)..B, ‖K B f r‖^2) ≤ (n:ℝ)/((n:ℝ)+1)*testPower ν g ε f := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨c,a⟩ := reversed_trace hν hg he hn hf ((n:ℝ)*B).toNNReal
  rw [Real.coe_toNNReal _ (mul_nonneg h.le hb)] at a
  refine ⟨continuous_const.smul (c.comp (continuous_const.mul (continuous_const.sub continuous_id))),?_⟩
  let k := fun t => ‖P f t‖^2
  have e : (∫ r in (0:ℝ)..B, k (n*(B-r)))=(n:ℝ)⁻¹*(∫ t in (0:ℝ)..n*B, k t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r => k (n*r)) B,
      sub_self,sub_zero,intervalIntegral.integral_comp_mul_left k h.ne',mul_zero,smul_eq_mul]
  unfold clockPair
  simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [intervalIntegral.integral_const_mul,e]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (inv_nonneg.mpr h.le))
    (sq_nonneg _)).trans_eq ?_
  have m : 0<area M := by have := NeZero.pos M; unfold area; positivity
  unfold testPower slabVolume
  field_simp

theorem clock_pair_uniform {f : Phase n M → ℂ} (hf : MemLp f 2 G) {B : ℝ} (hb : 0≤B) :
    (∫ r in (0:ℝ)..B, ‖K B f r‖^2) ≤ testPower ν g ε f := by
  have a : 0≤testPower ν g ε f :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) slab_volume_pos.le
  exact (clock_pair_square hν hg he hn hf hb).2.trans
    (mul_le_of_le_one_left a ((div_le_one (by positivity)).mpr (by linarith)))


end
end SlabHeat3D
