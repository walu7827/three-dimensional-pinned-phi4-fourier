import SlabHeat3D.FrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

open scoped Interval
variable {d : ℕ} [NeZero d]

def closedCell (i : Fin d) := Icc ((i.val:ℝ)/d) (((i.val:ℝ)+1)/d)

theorem mesh_difference_bound (i : Fin d) {f : ℝ → ℂ} (hf : Continuous f) (c : ℂ)
    {ε : ℝ} (h : ∀ x ∈ closedCell i,‖f x-c‖≤ε) : ‖meshMean i f-c‖≤ε := by
  let l := (i.val:ℝ)/d
  let r := ((i.val:ℝ)+1)/d
  have e : l≤r := (mesh_bounds i).2.1
  have t : (d:ℝ)*(r-l)=1 := by
    have p : (d:ℝ)≠0 := by exact_mod_cast NeZero.ne d
    unfold l r
    field_simp
    ring
  have a : meshMean i f-c=(d:ℂ)*(∫ x in l..r,f x-c) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,mul_sub,
      Complex.real_smul,←mul_assoc,show (d:ℂ)*((r-l:ℝ):ℂ)=1 by exact_mod_cast t,one_mul]
    rfl
  rw [a,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=l) (b:=r) (f:=fun x => f x-c) (C:=ε) (fun x hx => ?_)) (Nat.cast_nonneg d)).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr e),mul_comm ε,←mul_assoc,t,one_mul]
  · rw [uIoc_of_le e] at hx
    exact h x ⟨hx.1.le,hx.2⟩

theorem closed_cell_near {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) {δ : ℝ}
    (hd : 1/(d:ℝ)<δ) {y : ℝ} (hy : y ∈ closedCell (cellIndex d x)) : dist y x<δ := by
  have p : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have l := (div_le_iff₀ p).mpr (Nat.floor_le (mul_nonneg hx.1 p.le))
  have r := (lt_div_iff₀ p).mpr (Nat.lt_floor_add_one (x*d))
  rw [closedCell,Set.mem_Icc,cell_index_value hx,add_div] at hy
  rw [add_div] at r
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end SlabHeat3D
