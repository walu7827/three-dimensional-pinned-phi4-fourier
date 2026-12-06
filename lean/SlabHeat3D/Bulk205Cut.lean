import SlabHeat3D.Bulk205Roots
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)

omit [NeZero M] in
theorem band_matrix205 (d : ℕ) :
    (band204 d : G)=Matrix.diagonal (fun i => if phaseDepth205 i≤d then 1 else 0) := by
  ext i j
  cases i <;> cases j <;>
    simp [band204,mask204,phaseDepth205,depth205,site192,Matrix.diagonal_apply]

theorem cut205 {A B F T : G} {d : ℕ}
    (m : Match205 phaseDepth205 phaseDepth205 d F T)
    {C e : ℝ} (ha : ‖A‖≤C) (hb : ‖B‖≤C) (hf : ‖A-F‖≤e) (ht : ‖B-T‖≤e)
    (h : Fin (k+1)) (x : X) :
    layerSize (leg194 (A-B) h x)≤
      (e+e)*layerSize x+(C+e+(C+e))*layerSize (leg194 (band204 d) h x) := by
  have eq : (F-T)*band204 d=F-T := by
    rw [band_matrix205]
    ext i j
    rw [Matrix.mul_diagonal]
    split
    · simp
    next z => simp [m.same i j (Or.inr (lt_of_not_ge z))]
  have u : ‖A-F-(B-T)‖≤e+e := (norm_sub_le _ _).trans (add_le_add hf ht)
  have v : ‖F-T‖≤C+e+(C+e) := by
    have a := norm_sub_le A (A-F)
    have b := norm_sub_le B (B-T)
    rw [sub_sub_cancel] at a b
    exact (norm_sub_le _ _).trans (add_le_add (a.trans (add_le_add ha hf)) (b.trans (add_le_add hb ht)))
  have w : leg194 (A-B) h x=leg194 (A-F-(B-T)) h x+leg194 (F-T) h (leg194 (band204 d) h x) := by
    rw [←compose203,eq,show A-B=A-F-(B-T)+(F-T) by abel]
    exact (mark204 h x).map_add _ _
  rw [w]
  exact (add_size202 _ _).trans (add_le_add
    ((leg_size202 _ h x).trans (mul_le_mul_of_nonneg_right u (layer_size_nonneg _)))
    ((leg_size202 _ h _).trans (mul_le_mul_of_nonneg_right v (layer_size_nonneg _))))

end
end SlabHeat3D.EulerSum
