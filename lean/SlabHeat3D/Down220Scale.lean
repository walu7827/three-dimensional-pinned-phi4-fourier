import SlabHeat3D.Down220Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+4)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "V" => slabVolume n M
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
open scoped ContDiff Interval

/-- The two terms in the R22 (195) error after dividing by ε².
D bounds the layer, T bounds the scaled pair reads. -/
def loss220 (ν : ℝ) (k : ℕ) (D T : ℝ) (n : ℕ) (ε : ℝ) :=
  Real.sqrt (2*((k+2).factorial:ℝ))*
    (|pairCost195 ν 1 (k+1)| * (T/Real.sqrt n)+ε*(|sizeCost195 ν 1 (k+1)| * D))

theorem loss_pos220 (ν : ℝ) (k : ℕ) {D T : ℝ} (dp : 0≤D) (tp : 0≤T) (n : ℕ) {e : ℝ}
    (ep : 0≤e) : 0≤loss220 ν k D T n e := by unfold loss220; positivity

theorem loss_bound220 (hn : 0<n) (sm : ε*radius195 ν 1 (k+1)≤1/10) (small : budget)
    {x : Y} (sym : x ∈ symmetricTensors J (k+4)) {D T : ℝ} (tp : 0≤T)
    (h : layerSize x≤D ∧ reads215 W 0 x T) :
    ‖defect220 p a s k x‖/Real.sqrt V≤ε^2*loss220 ν k D T n ε := by
  refine (defect_bound220 p a s hn sm small x sym).trans ?_
  rw [loss220,mul_left_comm (ε^2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_
    (mul_le_mul_of_nonneg_left ?_ a)) (sq_nonneg _)) (Real.sqrt_nonneg _)
  · exact mul_le_mul (le_abs_self _) (zero_pair220 p a s hn tp h.2)
      (pair_at_zero_nonneg _ _) (abs_nonneg _)
  · exact mul_le_mul (le_abs_self _) h.1 (layer_size_nonneg _) (abs_nonneg _)

theorem loss_limit220 {e : ℕ → ℝ} (ez : Tendsto e atTop (𝓝 0)) (ν : ℝ)
    (k : ℕ) (D T : ℝ) : Tendsto (fun n => loss220 ν k D T n (e n)) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => T/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [loss220] using ((z.const_mul |pairCost195 ν 1 (k+1)|).add
    (ez.mul_const (|sizeCost195 ν 1 (k+1)| * D))).const_mul (Real.sqrt (2*((k+2).factorial:ℝ)))

theorem budgets220 {e : ℕ → ℝ} (ez : Tendsto e atTop (𝓝 0)) (ν : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop,e n*radius195 ν 1 (k+1)≤1/10 ∧
      e n*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10 := by
  have q (c : ℝ) := (ez.mul_const c).eventually_le_const (show 0*c<1/10 by norm_num)
  exact (q _).and (q _)

end
end SlabHeat3D.EulerSum
