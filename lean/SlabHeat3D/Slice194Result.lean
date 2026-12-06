import SlabHeat3D.Slice194Inverse
import SlabHeat3D.Slice194Weak
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale hd aspect hg in
/-- R22 (194) for the actual diagonal generator on every fixed layer.
The same orthogonal Gram, projection and integrable frequency majorant
work across the entire frequency line. The mass shift includes the
minus sign and the order of multiplication D_* Cᵀ. -/
theorem physical_diagonal194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let V := W n s
      let T := symmetricTensors (Jₙ n) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (E : T ≃ₗ[ℂ] T) (Q : T →ₗ[ℂ] T),
        DiagonalGradeEstimate V ν 1 (ε n) (radius195 ν 1 (layerPred j)) O E Q ∧
        ∀ η : ℝ,let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
        layerSize ((Q K).val-harmonicAction V K.val-
          (3*(ε n:ℂ)) • selectedDrift V V⁻¹ K.val-
          (ε n:ℂ)^2 • massShift194 (star194 V ν (ε n)) V K.val)≤ε n^2*(t*b η) := by
  obtain ⟨b,ib,bp,hb⟩ := physical_cross194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨c,ic,cp,hc⟩ := slice_multi194 p a scale hd aspect g hg ha d hB β l j (layerPred j+2) true
  obtain ⟨f,ifr,fp,hf⟩ := physical_return194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨w,iw,wp,hw⟩ := frequency195 p a scale hd aspect g hg ha d hB β l j
  let L := layerPred j+3
  let R := radius195 ν 1 (layerPred j)
  let A := (L:ℝ)^2*driftCost ν 1
  let C := (L:ℝ)*forceGapCost ν*driftCost ν 1
  have rp : 0≤R := (Real.exp_pos _).le
  have dp := zero_le_one.trans (drift_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have ap : 0≤A := by unfold A; positivity
  have gp := force_gap_cost_nonneg p
  have cp' : 0≤C := by unfold C; positivity
  refine ⟨fun η => 2*((b η+A*c η)+(f η+f η+C*w η)),
    ((ib.add (ic.const_mul A)).add ((ifr.add ifr).add (iw.const_mul C))).const_mul 2,
    fun η => mul_nonneg (by norm_num) (add_nonneg (add_nonneg (bp η) (mul_nonneg ap (cp η)))
      (add_nonneg (add_nonneg (fp η) (fp η)) (mul_nonneg cp' (wp η)))),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n*R≤t := by
    apply ((coupling198 a scale).mul_const R).eventually_le_const
    simpa using ht
  filter_upwards [small,hb t ht,hc t ht,hf t ht,hw] with n sm cross multi ret freq
  obtain ⟨s,O,E,Q,diag,read⟩ := ret
  obtain ⟨_,u⟩ := cross
  obtain ⟨_,v⟩ := multi
  obtain ⟨_,z⟩ := freq
  refine ⟨s,O,E,Q,diag,fun η => ?_⟩
  let V := W n s
  let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
  obtain ⟨Y,Z,hy,hz,_,sel,main⟩ := read η
  let r := ε n^2*(t*b η)+A*(ε n^2*(t*c η))
  have rp' : 0≤r := add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg ht.le (bp η)))
    (mul_nonneg ap (mul_nonneg (sq_nonneg _) (mul_nonneg ht.le (cp η))))
  refine (close_diagonal194 p (a n) s diag rp K Y Z hy hz rp' ?_).trans ?_
  · intro H
    rw [show r=ε n^2*(t*b η)+A*(ε n^2*(t*c η)) from rfl,add_mul]
    exact (weak194 p (a n) s diag H K).trans (add_le_add (u η H)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (v η) ap) (layer_size_nonneg _)))
  · have mass := mul_le_mul sm (mul_le_mul_of_nonneg_left (z η).1 cp')
      (mul_nonneg cp' (layer_size_nonneg _)) ht.le
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (add_le_add (add_le_add main sel) (mul_le_mul_of_nonneg_left mass (sq_nonneg _))))
      (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    unfold r
    ring

end
end SlabHeat3D.EulerSum
