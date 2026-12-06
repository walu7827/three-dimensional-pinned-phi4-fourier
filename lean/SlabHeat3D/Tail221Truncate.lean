import SlabHeat3D.Tail221Price
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- A summable input-indexed bound controls the discarded terms.
The final same-degree term occurs once and has no incoming descent. -/
theorem truncate221 {g : ℕ → ℝ} (gp : ∀ i,0≤g i) (sg : Summable g) {t : ℝ} (tp : 0<t) :
    ∀ᶠ J : ℕ in atTop,∀ m≥J,∀ a : ℂ,∀ b : ℕ → ℂ,∀ z : ℂ,
      (∀ i<m,‖b i‖≤g i+g (i+1)) → ‖z‖≤g m →
      ‖a+(∑ i ∈ range m,b i)+z‖≤t/2 →
      ‖a+(∑ i ∈ range J,b i)‖≤t := by
  let f := fun i => g i+g (i+1)
  have fp (i) : 0≤f i := add_nonneg (gp _) (gp _)
  have sf : Summable f := sg.add ((summable_nat_add_iff 1).mpr sg)
  filter_upwards [(tendsto_sum_nat_add f).eventually_le_const (half_pos tp)]
    with J h m hm a b z v w q
  let d := m-J
  have eq : J+d=m := by unfold d; omega
  have e : (∑ i ∈ range m,b i)=(∑ i ∈ range J,b i)+∑ i ∈ range d,b (J+i) := by
    nth_rw 1 [←eq]
    exact sum_range_add ..
  have r : ‖(∑ i ∈ range d,b (J+i))+z‖≤t/2 := by
    refine (norm_add_le ..).trans ((add_le_add (norm_sum_le ..) w).trans ?_)
    refine le_trans ?_ (((summable_nat_add_iff J).mpr sf).sum_le_tsum (range (d+1))
      (fun _ _ => fp _ ) |>.trans h)
    rw [sum_range_succ]
    refine add_le_add (sum_le_sum fun i hi => ?_) ?_
    · rw [Nat.add_comm i J]
      exact v _ (by have := mem_range.mp hi; omega)
    · rw [Nat.add_comm d J,eq]
      exact le_add_of_nonneg_right (gp _)
  have bnd := (norm_sub_le (a+(∑ i ∈ range m,b i)+z)
    ((∑ i ∈ range d,b (J+i))+z)).trans (add_le_add q r)
  rw [e,show t/2+t/2=t by ring,show a+((∑ i ∈ range J,b i)+∑ i ∈ range d,b (J+i))+z-
    ((∑ i ∈ range d,b (J+i))+z)=a+(∑ i ∈ range J,b i) by abel] at bnd
  exact bnd

end
end SlabHeat3D.EulerSum
