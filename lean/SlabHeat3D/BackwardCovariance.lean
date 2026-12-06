import SlabHeat3D.UniformInheritedRead
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- R10 (83). The backward argument runs from 0 to 12h. -/
def backwardReading (B : Mat) (u : ℝ) (a v : J → ℝ) (s : ℝ) :=
  a ⬝ᵥ oneCoefficientFlow B (u-s) v

theorem backward_reading_deriv (B : Mat) (u : ℝ) (a v : J → ℝ) (s : ℝ) :
    HasDerivAt (backwardReading B u a v)
      (backwardReading B u (-(energyDriftMatrix B *ᵥ a)) v s) s := by
  have st : HasDerivAt (fun r : ℝ => u-r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub u
  have hd := (one_coefficient_flow_derivative B v (u-s)).scomp s st
  have d (j : J) : HasDerivAt (fun r => oneCoefficientFlow B (u-r) v j)
      (-(((energyDriftMatrix B)ᵀ *ᵥ oneCoefficientFlow B (u-s) v) j)) s := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt s hd
  have h := HasDerivAt.fun_sum (u:=univ) (fun j _ => (d j).const_mul (a j))
  simp only [mul_neg,sum_neg_distrib] at h
  unfold backwardReading
  rw [neg_dotProduct,dotProduct_comm (energyDriftMatrix B *ᵥ a),Matrix.dotProduct_mulVec,
    ←Matrix.mulVec_transpose,dotProduct_comm _ a]
  exact h

def backwardRow (B : Mat) (a : J → ℝ) : ℕ → J → ℝ
  | 0 => a
  | r+1 => -(energyDriftMatrix B *ᵥ backwardRow B a r)

theorem backward_iterated (B : Mat) (u : ℝ) (a v : J → ℝ) (r : ℕ) :
    iteratedDeriv r (backwardReading B u a v)=backwardReading B u (backwardRow B a r) v := by
  induction r with
  | zero => simp [backwardRow]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    exact (backward_reading_deriv B u _ v s).deriv

theorem backward_smooth (B : Mat) (u : ℝ) (a v : J → ℝ) (r : ℕ) :
    ContDiff ℝ r (backwardReading B u a v) := by
  induction r generalizing a with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (backward_reading_deriv B u a v s).continuousAt
  | succ r ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s => (backward_reading_deriv B u a v s).differentiableAt,
      fun h => False.elim (by simp at h),?_⟩
    rw [show deriv (backwardReading B u a v)=backwardReading B u (-(energyDriftMatrix B *ᵥ a)) v
      from funext fun s => (backward_reading_deriv B u a v s).deriv]
    exact ih _

end
end SlabHeat3D
