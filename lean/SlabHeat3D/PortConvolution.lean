import SlabHeat3D.PortReading
import SlabHeat3D.MinimumIntegral
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]

def weightedPort (o : BathPort M) (f : ℝ → ℝ) (t : ℝ) : BathL2 M :=
  ∫ r in (0:ℝ)..t, f r • portL2 o r

theorem weighted_port_test (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) (z : BathL2 M) :
    ⟪z,weightedPort o f t⟫_ℝ=∫ r in (0:ℝ)..t, f r*⟪z,portL2 o r⟫_ℝ := by
  have h := (innerSL ℝ z).intervalIntegral_comp_comm
    ((hf.smul (port_l2_continuous o)).intervalIntegrable (μ:=volume) 0 t)
  change (∫ r in (0:ℝ)..t, ⟪z,f r • portL2 o r⟫_ℝ)=_ at h
  simp_rw [real_inner_smul_right] at h
  exact h.symm

theorem weighted_port_pair_le (o p : BathPort M) {s t : ℝ}
    (F : BackwardResponse s) (G : BackwardResponse t) (a : 0≤s) (b : s≤t) :
    ⟪weightedPort o F.p s,weightedPort p G.p t⟫_ℝ=
      if o=p then ∫ r in (0:ℝ)..s, F.q r*G.q r else 0 := by
  rw [real_inner_comm,weighted_port_test o F.cont]
  by_cases e : o=p
  · rw [if_pos e,←F.minimum_pair G a b]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le a]
    intro u hu
    dsimp only
    rw [real_inner_comm,weighted_port_test p G.cont]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (a.trans b)]
    intro r hr
    dsimp only
    rw [port_inner,if_pos e,max_eq_left hu.1,max_eq_left hr.1]
  rw [if_neg e]
  have h (r : ℝ) : ⟪weightedPort p G.p t,portL2 o r⟫_ℝ=0 := by
    rw [real_inner_comm,weighted_port_test p G.cont]
    simp [port_inner,e]
  simp [h]

theorem weighted_port_pair (o p : BathPort M) {s t : ℝ}
    (F : BackwardResponse s) (G : BackwardResponse t) (a : 0≤s) (b : 0≤t) :
    ⟪weightedPort o F.p s,weightedPort p G.p t⟫_ℝ=
      if o=p then ∫ r in Ioc 0 (min s t), F.q r*G.q r else 0 := by
  rw [←intervalIntegral.integral_of_le (le_min a b)]
  rcases le_total s t with h|h
  · rw [min_eq_left h,weighted_port_pair_le o p F G a h]
  rw [min_eq_right h,real_inner_comm,weighted_port_pair_le p o G F b h]
  simp only [eq_comm (a:=p) (b:=o),mul_comm (G.q _) (F.q _)]


end
end SlabHeat3D
