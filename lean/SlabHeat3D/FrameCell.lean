import SlabHeat3D.FacePolynomialError
import Mathlib.MeasureTheory.Function.Floor
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

/-- The half-open convention only chooses representatives at cell boundaries. -/
def cellLaw : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

instance cell_probability : IsProbabilityMeasure cellLaw := by
  constructor
  simp [cellLaw,Real.volume_Ico]

def cellIndex (d : ℕ) [NeZero d] (x : ℝ) : Fin d := (⌊x*d⌋₊ : Fin d)

variable {d : ℕ} [NeZero d]

theorem cell_index_measurable : Measurable (cellIndex d) := by
  have h : Measurable (fun x : ℝ => ⌊x*d⌋₊) := (measurable_id.mul measurable_const).nat_floor
  exact (Measurable.of_discrete (f:=fun i : ℕ => (i:Fin d))).comp h

theorem cell_index_value {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (cellIndex d x).val=⌊x*d⌋₊ := by
  have p : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  rw [cellIndex,Fin.val_natCast,Nat.mod_eq_of_lt]
  exact (Nat.floor_lt (mul_nonneg hx.1 p.le)).mpr (by nlinarith [hx.2])

theorem cell_fibre_volume (i : Fin d) : cellLaw {x | cellIndex d x=i}=ENNReal.ofReal (1/(d:ℝ)) := by
  have p : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have m : MeasurableSet {x | cellIndex d x=i} :=
    cell_index_measurable (measurableSet_singleton i)
  have e : {x | cellIndex d x=i} ∩ Ico (0:ℝ) 1=Ico ((i.val:ℝ)/d) (((i.val:ℝ)+1)/d) := by
    ext x
    have t (hx : x ∈ Ico (0:ℝ) 1) : cellIndex d x=i ↔
        x ∈ Ico ((i.val:ℝ)/d) (((i.val:ℝ)+1)/d) := by
      rw [←Fin.val_inj,cell_index_value hx,Nat.floor_eq_iff (mul_nonneg hx.1 p.le),
        Set.mem_Ico,div_le_iff₀ p,lt_div_iff₀ p]
    constructor
    · exact fun h => (t h.2).mp h.1
    · intro h
      have hx : x ∈ Ico (0:ℝ) 1 := ⟨(mesh_bounds i).1.trans h.1,h.2.trans_le (mesh_bounds i).2.2⟩
      exact ⟨(t hx).mpr h,hx⟩
  rw [cellLaw,Measure.restrict_apply m,e,Real.volume_Ico,add_div,add_sub_cancel_left]

theorem cell_left_limit {d : ℕ → ℕ} [∀ n,NeZero (d n)] (hd : Tendsto d atTop atTop)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => ((cellIndex (d n) x).val:ℝ)/d n) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd)
  apply squeeze_zero (fun _ => norm_nonneg _) _ t
  intro n
  have p : (0:ℝ)<d n := by exact_mod_cast NeZero.pos (d n)
  rw [Real.norm_eq_abs,cell_index_value hx,abs_of_nonpos
    (sub_nonpos.mpr ((div_le_iff₀ p).mpr (Nat.floor_le (mul_nonneg hx.1 p.le)))),neg_sub]
  change _≤1/(d n:ℝ)
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ p]
  linarith [Nat.lt_floor_add_one (x*d n)]

end
end SlabHeat3D
