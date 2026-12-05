import SlabHeat3D.QuantizedLimit
import SlabHeat3D.PhysicalFaceHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ) (j : ℕ) (m : ℕ → ℕ) [∀ n,NeZero (m n)]
include hν

private theorem face_symbol_majorant :
    let P := faceFejer ν ℓ l q j
    let B := ⨆ x,‖energyOp (slabSymbol P x)‖
    B≤2 ∧ ∃ a : ℕ → ℝ,Tendsto a atTop (𝓝 B) ∧ ∀ n,quantizedNorm P n (m n)≤a n := by
  let P := faceFejer ν ℓ l q j
  let f := fun x => ‖energyOp (slabSymbol P x)‖
  have h (x) : f x≤2 :=
    energy_op_bound _ (by norm_num) (face_fejer_action_bound hν ℓ l q j x)
  have b : BddAbove (Set.range f) := ⟨2,by rintro _ ⟨x,rfl⟩; exact h x⟩
  have a (x) : f x≤⨆ y,f y := le_ciSup b x
  have z : 0≤⨆ y,f y := (norm_nonneg _).trans (a (0,0,0,0))
  refine ⟨ciSup_le h,quantized_majorant m P (fun i => fejerFreq i.1.2.1)
    (fun i => fejerEntry (faceMatrixEntry ν ℓ l q i.2.1 i.2.2) i.1)
    (fun _ _ => rfl) z ?_⟩
  intro x _ w
  exact (energy_op_action _ w).trans (mul_le_mul_of_nonneg_right (a x) (coeff_nonneg w))

/-- R6 between (51) and (52). The very same P_j as in the ordered
Hilbert–Schmidt limit. Only the limiting bound is uniform in j. -/
theorem physical_quantized_bound :
    let P := faceFejer ν ℓ l q j
    limsup (fun n => quantizedNorm P n (m n)) atTop≤(⨆ x,‖energyOp (slabSymbol P x)‖) ∧
      (⨆ x,‖energyOp (slabSymbol P x)‖)≤2 := by
  obtain ⟨b,a,ha,h⟩ := face_symbol_majorant hν ℓ l q j m
  have lo : ∀ᶠ n in atTop,0≤quantizedNorm (faceFejer ν ℓ l q j) n (m n) :=
    Eventually.of_forall fun _ => norm_nonneg _
  exact ⟨(limsup_le_limsup (Eventually.of_forall h)
    (isBoundedUnder_of_eventually_ge lo).isCoboundedUnder_le ha.isBoundedUnder_le).trans ha.limsup_eq.le,b⟩

/-- Form used under multiplication. The size threshold may depend on j. -/
theorem physical_quantized_eventually {C : ℝ} (hc : 2<C) :
    ∀ᶠ n in atTop,∀ v : SlabCoord (Site n (m n)) → ℂ,
      cLength (fun a => ∑ b,slabQuantize (faceFejer ν ℓ l q j) a b*v b)≤C*cLength v := by
  obtain ⟨b,a,ha,h⟩ := face_symbol_majorant hν ℓ l q j m
  filter_upwards [ha.eventually (gt_mem_nhds (b.trans_lt hc))] with n hn
  intro v
  exact (energy_op_action _ v).trans (mul_le_mul_of_nonneg_right
    ((h n).trans (le_of_lt hn)) (coeff_nonneg v))

end
end SlabHeat3D
