import SlabHeat3D.MacroDensitySum
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

/-- R21 §4. Array index i corresponds to paper layer i+2.
The cutoff counts intervals after the initial interval, so k=m+1. -/
def windowRatio : ℝ := 7/5
def windowExponent (i : ℕ) := 2*windowRatio^i
def windowTotal (m : ℕ) := ∑ i ∈ range m,windowExponent i
def windowTarget (n : ℕ) := (3/2:ℝ)*Real.log n

theorem window_ratio_gt : 1<windowRatio := by norm_num [windowRatio]
theorem window_ratio_pos : 0<windowRatio := zero_lt_one.trans window_ratio_gt

theorem window_total_step (m : ℕ) :
    windowTotal (m+1)=windowTotal m+windowExponent m := sum_range_succ _ _

theorem window_total_exact (m : ℕ) : windowTotal m=5*(windowRatio^m-1) := by
  induction m with
  | zero => simp [windowTotal]
  | succ m ih =>
    rw [window_total_step,ih,windowExponent,pow_succ]
    unfold windowRatio
    ring

theorem window_total_mono : Monotone windowTotal := by
  intro i j le
  rw [window_total_exact,window_total_exact]
  have h := pow_le_pow_right₀ window_ratio_gt.le le
  linarith

theorem window_cutoff_exists (n : ℕ) : ∃ m,windowTarget n≤windowTotal m := by
  obtain ⟨m,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt window_ratio_gt).eventually
    (eventually_ge_atTop (windowTarget n/5+1))).exists
  exact ⟨m,by rw [window_total_exact]; linarith⟩

def windowCount (n : ℕ) := Nat.find (window_cutoff_exists n)

theorem window_reaches (n : ℕ) : windowTarget n≤windowTotal (windowCount n) :=
  Nat.find_spec (window_cutoff_exists n)

theorem window_minimal {i n : ℕ} (h : i<windowCount n) : windowTotal i<windowTarget n :=
  lt_of_not_ge (Nat.find_min (window_cutoff_exists n) h)

theorem used_exponent_le {n i : ℕ} (h : i<windowCount n) :
    windowExponent i≤2+(3/5:ℝ)*Real.log n := by
  have e := window_minimal h
  rw [window_total_exact,windowTarget] at e
  unfold windowExponent
  linarith

theorem window_count_power (n : ℕ) :
    windowRatio^windowCount n≤windowRatio*(1+(3/10:ℝ)*Real.log n) := by
  cases eq : windowCount n with
  | zero =>
    have p : 0≤Real.log (n:ℝ) := by
      cases n with
      | zero => simp
      | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    rw [pow_zero]
    unfold windowRatio
    linarith
  | succ i =>
    have e := used_exponent_le (n:=n) (i:=i) (by omega)
    rw [pow_succ]
    unfold windowExponent at e
    exact (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_left (by linarith) window_ratio_pos.le)

theorem natural_log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem window_count_top : Tendsto windowCount atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [natural_log_top.eventually (eventually_ge_atTop (windowTotal m+1))] with n h
  by_contra! lt
  have b := (window_reaches n).trans (window_total_mono lt.le)
  have p : 0≤windowTotal m := by
    rw [window_total_exact]
    have := one_le_pow₀ (n:=m) window_ratio_gt.le
    linarith
  unfold windowTarget at b
  linarith

end
end SlabHeat3D
