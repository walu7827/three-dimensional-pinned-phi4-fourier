import SlabHeat3D.ExitBath
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {c : ℝ} (hc : 0<c) (b : Bool) (R : ℝ)

def amp232 (b : Bool) (R : ℝ) (j : ℕ) := impactSign (imageWall b j)*(R:ℂ)^j

def leg232 (c : ℝ) (b : Bool) (R : ℝ) (t : ℝ) := amp232 b R ⌊c*t⌋₊*(c:ℂ)

theorem flip232 (w : Bool) : impactSign (!w) = -impactSign w := by
  cases w <;> simp [impactSign]

theorem amp_next232 (j : ℕ) : amp232 b R (j+1) = -amp232 b R j*(R:ℂ) := by
  rw [amp232,amp232,imageWall,flip232,pow_succ]
  ring

include hc in
private theorem leg_integral232 (j : ℕ) {t : ℝ} (lo : j≤c*t) (hi : c*t≤(j:ℝ)+1) :
    IntervalIntegrable (leg232 c b R) volume (j/c) t ∧
    (∫ x in (j/c)..t,leg232 c b R x) = amp232 b R j*((c*t-j:ℝ):ℂ) := by
  have a := (div_le_iff₀' hc).mpr lo
  have e : leg232 c b R =ᵐ[volume.restrict (Ioc (j/c) t)] fun _ => amp232 b R j*(c:ℂ) := by
    rw [←Measure.restrict_congr_set Ico_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have v := (div_le_iff₀' hc).mp hx.1
    have w := (mul_lt_mul_of_pos_left hx.2 hc).trans_le hi
    rw [leg232,Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) v) |>.mpr ⟨v,w⟩]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a]
    exact (integrable_const _).congr e.symm
  · rw [intervalIntegral.integral_of_le a,integral_congr_ae e,←intervalIntegral.integral_of_le a,
      intervalIntegral.integral_const,Complex.real_smul]
    push_cast
    have nz := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp

include hc in
theorem legs232 (t : ℝ) (ht : 0≤t) :
    let j := ⌊c*t⌋₊
    (∫ x in (0:ℝ)..t,leg232 c b R x) =
      (∑ i ∈ Finset.range j,amp232 b R i)+amp232 b R j*((c*t-j:ℝ):ℂ) := by
  have all (j : ℕ) : IntervalIntegrable (leg232 c b R) volume 0 (j/c) ∧
      (∫ x in (0:ℝ)..(j/c),leg232 c b R x)=∑ i ∈ Finset.range j,amp232 b R i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have z : c*((j.succ:ℝ)/c)=(j:ℝ)+1 := by rw [mul_div_cancel₀ _ hc.ne',Nat.cast_succ]
      have a := leg_integral232 hc b R j (t:=j.succ/c) (by rw [z]; linarith) z.le
      refine ⟨ih.1.trans a.1,?_⟩
      rw [←intervalIntegral.integral_add_adjacent_intervals ih.1 a.1,ih.2,a.2,z,sum_range_succ]
      simp
  let j := ⌊c*t⌋₊
  have a := leg_integral232 hc b R j (Nat.floor_le (mul_nonneg hc.le ht)) (Nat.lt_floor_add_one _).le
  rw [←intervalIntegral.integral_add_adjacent_intervals (all j).1 a.1,(all j).2,a.2]

theorem balance232 (j : ℕ) :
    (∑ i ∈ Finset.range j,amp232 b R i)+amp232 b R j/2 =
      impactSign b/2 + ∑ i ∈ Finset.range j,amp232 b R i*(1-(R:ℂ))/2 := by
  induction j with
  | zero => simp [amp232,imageWall]
  | succ j h =>
    rw [sum_range_succ,sum_range_succ,amp_next232]
    linear_combination h

end
end SlabHeat3D
