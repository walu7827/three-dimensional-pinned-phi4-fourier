import SlabHeat3D.Inner148Error
import SlabHeat3D.Inner148Harmonic
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- R17 §2, the ii contraction. The frame need only stay bounded on the
flight scale. The harmonic source gains (121) and the extra trace gains ε². -/
theorem r17_inner148 {ν B R d D : ℝ} (p : 0<ν) (hb : 0<B) (hd : 0≤R) (k : 0≤d) (m : 0≤D) :
    ∃ E C : ℝ,0<E ∧ 0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (a : 0≤ε),ε≤E →
      ∀ (s : 3*ε<ν^4),0<n → (n:ℝ)≤R*M → (n:ℝ)*ε^2≤D →
      ∀ A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ, ReturnInput A → PairBound A d →
      ∀ L ξ,0≤L → L≤B*n →
        let V := hartreeEnergyRoot n M p zero_le_one a s
        let z := quarticRead148 2 V ν ε L (B*n) ξ A
        ‖z‖≤C ∧ ∀ r,1≤r → r≤B*n → ‖z‖≤C*rate42 n ε ξ r := by
  have c := innerCost148_nonneg p d
  let K := B*D*innerCost148 ν d
  have v : 0≤K := by unfold K; positivity
  obtain ⟨E,C,ep,_,cp,j⟩ := innerHarmonic148 ν K B R p v hb.le hd
  have e := innerError148_nonneg p B K
  refine ⟨min E 1,innerError148 ν B K+C,lt_min ep zero_lt_one,add_nonneg e cp,?_⟩
  intro n M _ ε a small s hn ar scale A odd b L ξ l u V z
  let Y := innerMatrix148 V (diff148 V (gibbs n M ν 1 ε) (referenceGibbs V)) A L (B*n) ξ
  have f : ReturnFrame Y K := by
    apply frameRaise148 (innerMatrix148_frame p a s k b l u ξ)
    calc
      _ ≤ B*n*(innerCost148 ν d*ε^2) := mul_le_mul_of_nonneg_right (sub_le_self _ l) (by positivity)
      _ = B*((n:ℝ)*ε^2)*innerCost148 ν d := by ring
      _ ≤ K := by unfold K; gcongr
  let y := sourceRead ν 1 ε (B*n) ξ (energyAppellTensor V (referenceGibbs V) (triple148 V Y))
  have h := j n M ε ξ a (small.trans (min_le_left _ _)) s Y hn ar f
    (innerMatrix148_mirror p a s odd L (B*n) ξ)
  have w : ‖z-y‖ ≤ innerError148 ν B K*ε^2 := by
    dsimp only [z,quarticRead148]
    rw [innerClass148]
    exact innerRead148_error p a s hn hb.le v f ξ
  have t : ‖z‖≤‖z-y‖+‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (z-y) y
  have u₁ : ε≤1 := small.trans (min_le_right _ _)
  have u₂ : ε^2≤ε := by nlinarith
  constructor
  · exact t.trans (add_le_add (w.trans (mul_le_of_le_one_right e (u₂.trans u₁))) h.1)
  · intro r hr rt
    have q : ε≤rate42 n ε ξ r := by
      unfold rate42
      refine le_trans (le_mul_of_one_le_left a hr) (le_add_of_nonneg_of_le
        (by positivity) (mul_le_mul_of_nonneg_left ?_ (by linarith)))
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    rw [add_mul]
    exact t.trans (add_le_add (w.trans (mul_le_mul_of_nonneg_left (u₂.trans q) e)) (h.2 r hr rt))

end
end SlabHeat3D.EulerSum
