import SlabHeat3D.SourceBoxFourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- Put back the common volume division and the prefactor of (111).
Absolute frequency integrability is kept for the subsequent estimates. -/
theorem source_frequency_sum {b A D a d : ℝ → ℂ} {z : ℂ} (hz : z≠0) (V ε : ℂ)
    (i : Integrable (fun η => b η*(z*A η))) (j : Integrable (fun η => b η*(z*D η)))
    (ha : ∀ η,A η/V=a η) (hd : ∀ η,D η/V=d η) :
    Integrable (fun η => b η*(ε*a η+ε^2*d η)) ∧
    (ε*(∫ η,b η*(z*A η))+ε^2*(∫ η,b η*(z*D η)))/V=
      z*∫ η,b η*(ε*a η+ε^2*d η) := by
  let f := fun η => b η*(z*A η)
  let g := fun η => b η*(z*D η)
  have e : (fun η => b η*(ε*a η+ε^2*d η))=
      (fun η => ((ε*f η+ε^2*g η)/V)/z) := by
    funext η
    rw [←ha,←hd,eq_div_iff hz]
    unfold f g
    ring
  rw [e]
  have u : Integrable (fun η => ε*f η) := i.const_mul _
  have v : Integrable (fun η => ε^2*g η) := j.const_mul _
  refine ⟨((u.add v).div_const _).div_const _,?_⟩
  rw [integral_div,integral_div,integral_add u v,integral_const_mul,integral_const_mul,
    mul_div_cancel₀ _ hz]

end
end SlabHeat3D
