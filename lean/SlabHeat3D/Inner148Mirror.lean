import SlabHeat3D.Inner148Integral
import SlabHeat3D.Inner148Frame
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "R" => fourLabelRows

theorem innerMatrix148_frame {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    ReturnFrame (innerMatrix148 U (diff148 U G H) A L T ξ)
      ((T-L)*(innerCost148 ν d*ε^2)) :=
  innerFrame148_integral _ _ _ u (fun _ ht => innerRows148_frame p a s k h (l.trans ht.1)) ξ

theorem diff148_mirror (b c : J) :
    diff148 U G H (packetMirror b) (packetMirror c)=diff148 U G H b c := by
  have e (μ : Measure Ph) (h : MeasurePreserving slabReflection μ μ) :
      (∫ x,energyChart U x (packetMirror b)*energyChart U x (packetMirror c) ∂μ)=
        ∫ x,energyChart U x b*energyChart U x c ∂μ := by
    have w := h.hasLaw.integral_comp
      (((energyLeg U b).hasTemperateGrowth.mul (energyLeg U c).hasTemperateGrowth).1.continuous.aestronglyMeasurable)
    change (∫ x,energyChart U (slabReflection x) b*energyChart U (slabReflection x) c ∂μ)=_ at w
    simp_rw [energy_chart_mirror p zero_le_one a s] at w
    exact w
  simp only [diff148,Matrix.of_apply,e G (true_slab_reflection ν ε),e H (mirror_reference p a s)]

theorem innerDiag148_mirror {A : Mat} (h : ReturnInput A) (t : ℝ) (v : Fin 4) (j : Fin 3) (i : S) :
    innerDiag148 U (diff148 U G H) A t v j (mirrorSite i)=
      (sign44 (pairedTail v (j.succAbove 0))*sign44 (pairedTail v (j.succAbove 1)))*
        innerDiag148 U (diff148 U G H) A t v j i := by
  unfold innerDiag148 cPair
  rw [←packetMirror.sum_comp,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [←packetMirror.sum_comp,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [rows148_mirror p a s h.2,rows148_mirror p a s h.2,diff148_mirror p a s]
  ring

theorem innerMatrix148_mirror {A : Mat} (h : ReturnInput A) (L T ξ : ℝ) (l : S) (b : J) :
    let Y := innerMatrix148 U (diff148 U G H) A L T ξ
    Y (mirrorSite l) (packetMirror b)= -Y l b := by
  dsimp only [innerMatrix148]
  rw [←integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [←mul_neg]
  congr 1
  simp only [innerRows148,Finset.sum_apply,innerStep148,←sum_neg_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  rw [←mirrorSite.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  have e := rows148_mirror p a s h.2 t i v (.inr l)
  change link148 U A t v (mirrorSite i) (mirrorSite l)=sign44 v*link148 U A t v i l at e
  rw [e,innerDiag148_mirror p a s h,rows148_mirror p a s h.2]
  linear_combination (link148 U A t v i l*innerDiag148 U (diff148 U G H) A t v j i*
    R U A t i (pairedTail v j) b)*innerSign148 v j

end
end SlabHeat3D.EulerSum
