import SlabHeat3D.Cut148Faces
import SlabHeat3D.Cut148Orbit
import SlabHeat3D.SixthReadChange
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
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

local notation "Six" => Fin 6 → J

theorem row148_cont (V : Root) (A : Mat) (i : S) (v : Fin 4) (b : J) :
    Continuous (fun t => fourLabelRows V A t i v b) :=
  continuous_iff_continuousAt.mpr fun t => (labelled44_deriv V A v i b t).continuousAt

theorem labelled148_cont (V : Root) (A : Mat) (u : Six) :
    Continuous (fun t => labelledSixth V A t u) := by
  simp only [labelledSixth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    attachThree,attachLeg,slotTail,rowTensor]
  have h := row148_cont V A
  fun_prop

def raw148 (V : Root) (A : Mat) (L T ξ : ℝ) : ComplexSlots J 6 :=
  fun u => ∫ t in Icc L T,portPhase ξ t*labelledSixth V A t u

theorem test148_raw (V : Root) (A : Mat) (L T ξ : ℝ) (f : Six → ℂ) :
    (∑ u,f u*raw148 V A L T ξ u)=
      ∫ t in Icc L T,portPhase ξ t*∑ u,f u*labelledSixth V A t u := by
  have h (u) : Continuous (fun t => f u*(portPhase ξ t*labelledSixth V A t u)) :=
    continuous_const.mul ((phase_cont ξ).mul (labelled148_cont V A u))
  simp only [raw148,←integral_const_mul]
  rw [←integral_finset_sum _ (fun u _ => (h u).integrableOn_Icc)]
  simp only [mul_sum,mul_left_comm (f _) (portPhase _ _)]

theorem test148_cut (V : Root) (A : Mat) (L T ξ : ℝ) (f : Six → ℂ)
    (h : ∀ σ u,f (slotPerm σ u)=f u) :
    (∑ u,f u*cut148 V A L T ξ u)=∑ u,f u*raw148 V A L T ξ u := by
  let X := fun t => portPhase ξ t • symSlots (labelledSixth V A t)
  have c (u) : Continuous (fun t => X t u) := by
    simp only [X,symSlots,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply]
    exact (phase_cont ξ).mul (continuous_const.mul
      (continuous_finset_sum _ fun σ _ => labelled148_cont V A (slotPerm σ u)))
  have b : Integrable X (volume.restrict (Icc L T)) :=
    integrable_pi_iff.mpr fun u => (c u).integrableOn_Icc
  have e (u) : cut148 V A L T ξ u=∫ t in Icc L T,X t u :=
    by change (∫ t in Icc L T,X t) u=_; rw [eval_integral (integrable_pi_iff.mp b)]
  rw [test148_raw]
  simp only [e,←integral_const_mul]
  rw [←integral_finset_sum _ (fun u _ => (show Continuous (fun t => f u*X t u) from continuous_const.mul (c u)).integrableOn_Icc)]
  simp only [X,Pi.smul_apply,smul_eq_mul,mul_left_comm (f _) (portPhase _ _),←mul_sum,
    sum148_sym h]

end
end SlabHeat3D.EulerSum
