import SlabHeat3D.FourthClock
import SlabHeat3D.MarkIntegral
import SlabHeat3D.ReturnFrame
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X : Type*} [Fintype X]

theorem return_mark_tail {L T : ℝ} (p : 0≤L) :
    (∫ t in Ioc L T,markDecay t)≤13*(1+L)^(-((1:ℝ)/13)) := by
  rcases le_total L T with q|q
  · rw [←intervalIntegral.integral_of_le q]
    unfold markDecay
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-((14:ℝ)/13))) 1]
    rw [integral_rpow (Or.inr ⟨by norm_num,by
      rw [uIcc_of_le (by linarith : 1+L≤1+T)]
      intro h; linarith only [h.1,p]⟩)]
    norm_num
    have h : 0≤(1+T)^(-((1:ℝ)/13)) := Real.rpow_nonneg (by linarith) _
    linarith
  · rw [Set.Ioc_eq_empty (not_lt_of_ge q),setIntegral_empty]
    positivity

theorem return_pair_tail {A : ℝ → X → X → ℂ} {L T K : ℝ} (p : 0≤L) (k : 0≤K)
    (c : ∀ a b,Continuous (fun t => A t a b))
    (h : ∀ t ∈ Ioc L T,PairBound (A t) (K*markDecay t)) (ξ : ℝ) :
    PairBound (fun a b => ∫ t in Ioc L T,portPhase ξ t*A t a b)
      (13*K*(1+L)^(-((1:ℝ)/13))) := by
  intro x y
  let B := fun t a b => portPhase ξ t*A t a b
  have i (a b : X) : IntegrableOn (fun t => B t a b) (Ioc L T) :=
    ((phase_cont ξ).mul (c a b)).integrableOn_Ioc
  have j : IntegrableOn markDecay (Ioc L T) :=
    ((mark_decay_cont T).integrableOn_compact isCompact_Icc).mono_set
      (fun _ ht => ⟨p.trans ht.1.le,ht.2⟩)
  rw [input_pair_integral i]
  let d := K*cLength x*cLength y
  have g : ‖∫ t in Ioc L T,cPair (B t) x y‖≤∫ t in Ioc L T,d*markDecay t := by
    apply norm_integral_le_of_norm_le (j.const_mul d)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have u := input_pair_scale (h t ht) (portPhase ξ t) x y
    rw [port_phase_unit,one_mul] at u
    exact u.trans_eq (by unfold d; ring)
  rw [integral_const_mul] at g
  exact (g.trans (mul_le_mul_of_nonneg_left (return_mark_tail (T:=T) p)
    (mul_nonneg (mul_nonneg k (coeff_nonneg x)) (coeff_nonneg y)))).trans_eq (by unfold d; ring)

end
end SlabHeat3D
