import SlabHeat3D.Quartic148Slice
import SlabHeat3D.Quartic148Path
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
local notation "Four" => Fin 4 → J

theorem leftQuartic148_point (V : Root) (D A : Mat) (t : ℝ) (b : Kept148)
    (h : count148 b.val=0) (y : Four) :
    singlePair148 D (labelledSixth V A t) b y=
      ∑ v,replaceQuartic148 V D v (∑ i,rowTensor (fourLabelRows V A t i)) y := by
  obtain ⟨m,k,w⟩ := leftPair148 b h
  rw [singlePair148_point]
  refine sum_congr rfl fun v _ => ?_
  rw [←(sites148 S).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [labelSlice,Finset.sum_apply,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  let f := (sites148 S).symm (i,l)
  let R := legs148 V A t v
  have q (j : Fin 6) (u : place148 j=true) : R j (f (place148 j))=posQuartic148 V l := by
    fin_cases j <;> first | rfl | contradiction
  have e : atPair148 D R f b=diagQuartic148 V D l := by
    unfold atPair148
    rw [q _ m,q _ k]
    rfl
  have z (j : Fin 3) : contracted148 R f b j.succ=fourLabelRows V A t i (pairedTail v j) := by
    unfold contracted148
    rw [w]
    fin_cases j <;> rfl
  change link148 V A t v i l*atPair148 D R f b*rowTensor (contracted148 R f b) y=
    diagQuartic148 V D l*labelSlice (rowTensor (fourLabelRows V A t i)) (.inr l) v
      (slotTail y)*posQuartic148 V l (y 0)
  rw [e,slice_row_tensor,Pi.smul_apply,smul_eq_mul,rowTensor,Fin.prod_univ_succ]
  simp_rw [z]
  have a : contracted148 R f b 0=posQuartic148 V l := anchorRow148 V A t v b f
  rw [a]
  unfold link148 rowTensor
  change _=diagQuartic148 V D l*(fourLabelRows V A t i v (.inr l)*
    ∏ j,fourLabelRows V A t i (pairedTail v j) (y j.succ))*_
  ring

/-- R17 §2, first case. The diagonal is independent of the integration
time. Apply the momentum read to the integrated, ordered four legs. -/
theorem leftQuartic148_cut (V : Root) (D A : Mat) {L : ℝ} (l : 0≤L)
    (T ξ : ℝ) (b : Kept148) (h : count148 b.val=0) :
    singlePair148 D (raw148 V A L T ξ) b=
      ∑ v,replaceQuartic148 V D v (firstTime148 V A L T ξ) := by
  funext y
  let X := fun t z => ∑ i,rowTensor (fourLabelRows V A t i) z
  have c (z : Four) : Continuous (fun t => X t z) := by
    simp only [X,rowTensor]
    exact continuous_finset_sum _ fun i _ => continuous_finset_prod _ fun j _ => row148_cont V A i j _
  let z := fun (v : Fin 4) (i : S) => slotPerm (Equiv.swap 0 v) (slotCons (.inr i) (slotTail y))
  let g := fun v i t => portPhase ξ t*(diagQuartic148 V D i*X t (z v i)*posQuartic148 V i (y 0))
  have u (v i) : IntegrableOn (g v i) (Icc L T) :=
    ((phase_cont ξ).mul ((continuous_const.mul (c (z v i))).mul continuous_const)).integrableOn_Icc
  rw [singlePair148_cut]
  simp_rw [leftQuartic148_point V D A _ b h]
  simp only [Finset.sum_apply,replaceQuartic148,labelSlice,firstTime148_apply V A l]
  change (∫ t in Icc L T,portPhase ξ t*(∑ v,∑ i,diagQuartic148 V D i*X t (z v i)*posQuartic148 V i (y 0)))=_
  simp only [mul_sum]
  change (∫ t in Icc L T,∑ v,∑ i,g v i t)=_
  rw [integral_finset_sum _ (fun v _ => integrable_finset_sum _ fun i _ => u v i)]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_finset_sum _ (fun i _ => u v i)]
  refine sum_congr rfl fun i _ => ?_
  rw [←integral_const_mul,←integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  unfold g X z
  simp only [←mul_sum]
  ring

end
end SlabHeat3D.EulerSum
