import SlabHeat3D.LabelledDensityBounds
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix

variable {M : ℕ} [NeZero M] {t : ℝ}

/-- Momentum reads retain a direct Brownian endpoint. Subtract the
terminal response only in the integrated part. -/
structure TerminalResponse (t : ℝ) where
  q : ℝ → ℝ
  p : ℝ → ℝ
  deriv : ∀ r,HasDerivAt q (-p r) r
  cont : Continuous p

namespace TerminalResponse
variable (F G : TerminalResponse t)

def centered : BackwardResponse t where
  q := fun r => F.q r-F.q t
  p := F.p
  end_zero := sub_self _
  deriv := fun r => (F.deriv r).sub_const _
  cont := F.cont

theorem continuous_q : Continuous F.q :=
  continuous_iff_continuousAt.mpr fun r => (F.deriv r).continuousAt

def sample (o : BathPort M) (w : BathSample M) :=
  F.q t*portValue o t w+pathPort o F.p t w

def vector (o : BathPort M) : BathL2 M := F.q t • portL2 o t+weightedPort o F.p t

theorem endpoint_pair (o p : BathPort M) (ht : 0≤t) :
    ⟪portL2 o t,weightedPort p F.p t⟫_ℝ=
      if o=p then ∫ r in (0:ℝ)..t,F.q r-F.q t else 0 := by
  rw [weighted_port_test p F.cont]
  by_cases e : o=p
  · rw [if_pos e,←show (∫ r in (0:ℝ)..t,F.centered.q r)=∫ r in (0:ℝ)..t,F.q r-F.q t from rfl,
      ←F.centered.minimum_integral ht le_rfl]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro r hr
    simp [port_inner,e,max_eq_left ht,max_eq_left hr.1,centered]
  simp [port_inner,e]

theorem vector_pair (o p : BathPort M) (ht : 0≤t) :
    ⟪F.vector o,G.vector p⟫_ℝ=
      if o=p then ∫ r in (0:ℝ)..t,F.q r*G.q r else 0 := by
  have w := weighted_port_pair_le o p F.centered G.centered ht le_rfl
  change ⟪weightedPort o F.p t,weightedPort p G.p t⟫_ℝ=if o=p then
    ∫ r in (0:ℝ)..t,(F.q r-F.q t)*(G.q r-G.q t) else 0 at w
  simp only [vector,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    port_inner,w,G.endpoint_pair o p ht]
  rw [←real_inner_comm (weightedPort o F.p t) (portL2 p t),F.endpoint_pair p o ht]
  by_cases e : o=p
  · subst p
    simp only [if_true,max_eq_left ht,min_self]
    have a := F.continuous_q
    have b := G.continuous_q
    simp only [sub_mul,mul_sub]
    repeat' rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  simp [e,Ne.symm e]

end TerminalResponse

end
end SlabHeat3D
