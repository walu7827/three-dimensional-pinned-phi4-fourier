import SlabHeat3D.Tail200Gap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

local notation "Quad" => J → J → ℂ

/-- The norm in (186) is outside the common frequency integral. -/
def Small200 (B : ℝ) (q : ℕ) (d : ℝ) (A : ℝ → Quad) : Prop :=
  let f := fun η => gap200 p a s B q η (halfSlots (A η))
  Integrable f ∧ ‖∫ η,f η‖<d

variable {B d : ℝ} {q : ℕ}

theorem Small200.mix (h : LinearGap200 (n:=n) (M:=M) p a s B q)
    {A D : ℝ → Quad} (u : Small200 p a s B q (d/2) A)
    (v : Small200 p a s B q (d/2) D) (c : ℂ) (hc : ‖c‖≤1) :
    Small200 p a s B q d (fun η => A η+c • D η) := by
  have eq (η) : gap200 p a s B q η (halfSlots (A η+c • D η))=
      gap200 p a s B q η (halfSlots (A η))+c*gap200 p a s B q η (halfSlots (D η)) := by
    obtain ⟨f,e⟩ := h η
    have z : halfSlots (A η+c • D η)=halfSlots (A η)+c • halfSlots (D η) := by
      funext i
      simp only [halfSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [z,e,e,e,map_add,map_smul,smul_eq_mul]
  unfold Small200
  simp_rw [eq]
  refine ⟨u.1.add (v.1.const_mul c),?_⟩
  rw [integral_add u.1 (v.1.const_mul c),integral_const_mul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  exact (add_lt_add u.2 ((mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt v.2)).trans_eq
    (add_halves d)

theorem gap200_weight (h : LinearGap200 (n:=n) (M:=M) p a s B q) (η : ℝ) (b : ℂ) (A : Quad) :
    gap200 p a s B q η (halfSlots (b • A))=b*gap200 p a s B q η (halfSlots A) := by
  obtain ⟨f,e⟩ := h η
  have z : halfSlots (b • A)=b • halfSlots A := by
    funext i
    simp only [halfSlots,Pi.smul_apply,smul_eq_mul]
    ring
  rw [z,e,e,map_smul,smul_eq_mul]

end
end SlabHeat3D.EulerSum
