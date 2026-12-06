import SlabHeat3D.BackwardNodes
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

/-- The integrable weight d in R20 (177) and R21 (183). -/
def markDecay (u : ℝ) := (1+u)^(-((14:ℝ)/13))

def backwardStep (u : ℝ) := (1+u)^(-((7:ℝ)/78))

theorem mark_decay_pos {u : ℝ} (hu : 0≤u) : 0<markDecay u := by
  unfold markDecay; positivity

theorem mark_decay_anti {u v : ℝ} (hu : 0≤u) (h : u≤v) : markDecay v≤markDecay u :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

theorem backward_step_pos {u : ℝ} (hu : 0≤u) : 0<backwardStep u := by
  unfold backwardStep; positivity

theorem backward_step_le {u : ℝ} (hu : 0≤u) : backwardStep u≤1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

theorem backward_step_balance {u : ℝ} (hu : 0≤u) :
    backwardStep u ^ 12=markDecay u ∧
    backwardStep u*markDecay u=(1+u)^(-((7:ℝ)/6)) := by
  unfold backwardStep markDecay
  constructor
  · rw [←Real.rpow_mul_natCast (by linarith : 0≤1+u)]
    norm_num
  · rw [←Real.rpow_add (by linarith : 0<1+u)]
    norm_num

theorem backward_window {u s : ℝ} (hu : 24≤u)
    (hs : s ∈ Icc (0:ℝ) (12*backwardStep u)) :
    0≤u-s ∧ u-s≤u ∧ (1+(u-s))^(-((7:ℝ)/6))≤
      (1/2:ℝ)^(-((7:ℝ)/6))*(backwardStep u*markDecay u) := by
  have p : 0≤u := by linarith
  have q := backward_step_le p
  refine ⟨by linarith [hs.2],by linarith [hs.1],?_⟩
  rw [(backward_step_balance p).2,←Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2]) (by norm_num)

theorem position_weight_le {u : ℝ} (hu : 0≤u) :
    (1+u)^(-((7:ℝ)/6))≤markDecay u :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end
end SlabHeat3D
