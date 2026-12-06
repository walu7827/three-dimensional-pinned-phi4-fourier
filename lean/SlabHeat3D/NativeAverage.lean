import SlabHeat3D.RecordMeasurable
import SlabHeat3D.RecordAverageError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- The complete outer averaging of the two quartic contractions in
R5 (40). The quadratic contribution (38) is accounted for separately. -/
theorem native_average_comparison {ν δ b A : ℝ} (p : 0<ν) (hd : 0<δ)
    (hb : δ≤b) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 0<n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (z T : ℝ),
      0<z → 1≤T → T≤δ*n →
      let W := hartreeEnergyRoot n M p oneSpring he hs
      let H := physicalHartree n M p oneSpring he hs
      let f := recordInner W H
      let g := periodicInner ν W T
      RecordIntegrable z (δ*n) (b*n) f ∧ RecordIntegrable z (δ*n) (b*n) g ∧
      ‖recordAverage z (δ*n) (b*n) f-recordAverage z (δ*n) (b*n) g‖≤
        (12*C*(1+T)^(-(1/6):ℝ)+shortContractionCost ν*(T+T^2)*
          (ε+Real.sqrt (1/((n:ℝ)+1))))+
        12*C*((20/δ+40)*(T/n*Real.log (2+n))) := by
  obtain ⟨E,C,hE,hE',hc,h⟩ := native_inner_comparison p (hd.le.trans hb) ha
  refine ⟨E,C,hE,hE',hc,?_⟩
  intro n M inst hn aspect ε he e hs z T hz hT le W H f g
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have h₀ := h n M aspect ε he e hs
  refine record_average_error (A:=12*C) hd np (mul_le_mul_of_nonneg_right hb np.le)
    hz hT (by positivity) (record_inner_measurable p he hs) (periodic_inner_measurable p he hs T)
    ?_ ?_
  · intro t ht l
    have a := h₀ l t 0 le_rfl ((mul_pos hd np).le.trans ht.1) ht.2
    dsimp only at a
    simpa [recordInner] using a
  · intro t ht l
    have d := h₀ l t T (zero_le_one.trans hT) (le.trans ht.1) ht.2
    refine d.trans_eq ?_
    unfold phasePenalty
    ring

end
end SlabHeat3D
