import SlabHeat3D.ShiftMatchedRows
import SlabHeat3D.SpatialDistance
import SlabHeat3D.SlabPolynomialBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- Replace the shifted position character's scalar weight by its limit.
The translation itself stays periodic on the same finite group. -/
def shiftMode (i j : Bool) (t : RowTerm) (z : ℂ) : SlabMode where
  output := i
  input := j
  normal := t.step.1
  first := t.step.2.1
  second := t.step.2.2
  coeff := fun x => z*fourier t.freq (unitAngle x)
  continuous := by fun_prop

theorem shift_mode_entry {n M : ℕ} [NeZero M] (i j v w : Bool) (t : RowTerm)
    (a b : Site n M) :
    modeMatrix (shiftMode i j t (t.weight n)) (energyIndex v a) (energyIndex w b)=
      if v=i then (if w=j then rowEntry t a b else 0) else 0 := by
  simp only [modeMatrix,index_eq_iff,(energy_index_read _ _).1,(energy_index_read _ _).2,
    shiftMode,modeStep,rowEntry,wrapStep]
  split_ifs <;> simp_all

theorem shift_mode_symbol (i j v w : Bool) (t : RowTerm) (x : PacketPoint) :
    modeSymbol (shiftMode i j t t.limit) x v w=
      if v=i then (if w=j then rowSymbol t x else 0) else 0 := by
  rfl

theorem shift_mode_gap {n M : ℕ} [NeZero M] (i j : Bool) (t : RowTerm)
    (v : SlabCoord (Site n M) → ℂ) :
    cLength (fun a => (∑ b,modeMatrix (shiftMode i j t (t.weight n)) a b*v b)-
      ∑ b,modeMatrix (shiftMode i j t t.limit) a b*v b)≤‖t.weight n-t.limit‖*cLength v := by
  have e (a b : SlabCoord (Site n M)) :
      modeMatrix (shiftMode i j t (t.weight n)) a b-modeMatrix (shiftMode i j t t.limit) a b=
        modeMatrix (shiftMode i j t (t.weight n-t.limit)) a b := by
    simp only [modeMatrix,shiftMode,modeStep]
    split_ifs <;> simp [sub_mul]
  simp_rw [←sum_sub_distrib,←sub_mul,e]
  apply mode_action_bound _ (norm_nonneg _)
  intro x _
  change ‖(t.weight n-t.limit)*fourier t.freq (unitAngle x)‖≤_
  rw [norm_mul,show ‖fourier t.freq (unitAngle x)‖=1 from Circle.norm_coe _,mul_one]

/-- The changing factors are only the scalar weights of the fixed shifts.
Bound their summed operator error before converting to the HS norm per site. -/
theorem shift_modes_limit {ι : Type} [Fintype ι] (i j : ι → Bool) (t : ι → RowTerm) :
    Tendsto (fun n => hsDistance (n:=n) (M:=m n)
      (slabQuantize (fun a => shiftMode (i a) (j a) (t a) ((t a).weight n)))
      (slabQuantize (fun a => shiftMode (i a) (j a) (t a) (t a).limit))) atTop (𝓝 0) := by
  let d := fun n => ∑ a,‖(t a).weight n-(t a).limit‖
  have l : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_finset_sum univ (fun a _ => ((t a).tends.sub_const (t a).limit).norm)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => Real.sqrt 2*(2*d n)) atTop (𝓝 0) from
      by simpa using (l.const_mul 2).const_mul (Real.sqrt 2))
  have p : 0≤d n := sum_nonneg fun _ _ => norm_nonneg _
  apply spatial_distance _ _ p
  intro v
  rw [Matrix.sub_mulVec]
  change cLength (fun x =>
    (∑ b,slabQuantize (fun a => shiftMode (i a) (j a) (t a) ((t a).weight n)) x b*v b)-
    ∑ b,slabQuantize (fun a => shiftMode (i a) (j a) (t a) (t a).limit) x b*v b)≤_
  simp only [slab_quantize_action]
  conv_lhs =>
    arg 1
    ext x
    rw [←sum_sub_distrib]
  refine (packet_sum_bound univ (fun a x =>
    (∑ b,modeMatrix (shiftMode (i a) (j a) (t a) ((t a).weight n)) x b*v b)-
      ∑ b,modeMatrix (shiftMode (i a) (j a) (t a) (t a).limit) x b*v b)).trans ?_
  refine (sum_le_sum (fun a _ => shift_mode_gap (i a) (j a) (t a) v)).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (by unfold d at *; linarith) (coeff_nonneg _)

end
end SlabHeat3D
