import SlabHeat3D.Read192Exponential
import SlabHeat3D.Read192Generator
import SlabHeat3D.Read192Series
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S
local notation "PhaseMat" => Matrix J J ℝ

private theorem series_near192 {G : PhaseMat} {r : ℕ} (h : near192 site192 site192 r G)
    (d : ℕ) : near192 site192 site192 (d*r) (series192 d G) := by
  have pow (k : ℕ) : near192 site192 site192 (k*r) (G^k) := by
    induction k with
    | zero =>
      intro i j far
      have ne : i≠j := by rintro rfl; simp [slab_steps_self] at far
      rw [pow_zero,one_apply_ne ne]
    | succ k ih =>
      rw [pow_succ,Nat.succ_mul]
      exact near_product192 ih h
  intro i j far
  rw [series192,Matrix.sum_apply]
  refine sum_eq_zero fun k hk => ?_
  have lt := lt_of_le_of_lt (Nat.mul_le_mul_right r (mem_range.mp hk).le) far
  rw [Matrix.smul_apply,pow k i j lt,smul_zero]

def propMatrix192 (B : Mat) (t : ℝ) : PhaseMat := coefficientEntry B t

/-- R22 after (193), with time fixed before taking the size limit.
The radius is independent of n, M and the allowed coupling. -/
theorem flow192 (t : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ F : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
        near192 site192 site192 r F ∧ ‖propMatrix192 B t-F‖≤δ := by
  have cp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  obtain ⟨d,η,ep,b⟩ := series_accuracy192 (mul_nonneg (norm_nonneg t) cp) hd
  obtain ⟨r,h⟩ := generator192 p t ep
  refine ⟨d*r,?_⟩
  intro n M _ ε a s
  obtain ⟨G,hg,e⟩ := h n M a s
  dsimp only
  refine ⟨series192 d G,series_near192 hg d,?_⟩
  have eq : propMatrix192 (hartreeEnergyRoot n M p zero_le_one a s) t=_ := coefficient_exp192 _ t
  rw [eq]
  apply b _ _ _ e
  rw [norm_smul,transpose_norm192]
  exact mul_le_mul_of_nonneg_left (op192 cp (energy_drift_bound p zero_le_one a s)) (norm_nonneg _)

end
end SlabHeat3D.EulerSum
