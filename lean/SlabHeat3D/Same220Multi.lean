import SlabHeat3D.Same220Read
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
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+3)

/-- R22 (194), crossing partitions with a multi-point block.
The same cutoff argument applies after the chosen drift leg. -/
theorem multi_same220 (dp : 0≤D) (j : ℕ) (second : Bool) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      ∀ h : Fin (k+3),
      layerSize (multi194 p (a n) s j second x)≤power194 second (ε n)*t ∧
      layerSize (multi194 p (a n) s j second (driftLeg (W n s) h x))≤power194 second (ε n)*t := by
  obtain ⟨G,gp,hg⟩ := (drift194 (m:=m) p a).1
  let L := k+3
  let C := forwardCost ν 1
  have cp : 0≤C := zero_le_one.trans (forward_cost_one zero_le_one)
  obtain ⟨r,u,up,cut⟩ := cutoff194 (G:=C^L*((1+G)*D)) (rate_pos194 p (j+L))
    (cost_pos194 (k:=j) (l:=L) p) (pow_nonneg cp (L-2)) tp
  filter_upwards [hg,reads_same220 p a k dp _ (chart194 (m:=m) p a) up] with n bound read
  intro s x hx h
  have applyBound (y : Xₙ n) (size : layerSize y≤(1+G)*D)
      (small : Reads194 (W n s) y (L-2) u) :
      layerSize (multi194 p (a n) s j second y)≤power194 second (ε n)*t := by
    refine (board194 p (a n) s j second r y up.le small).trans ?_
    apply mul_le_mul_of_nonneg_left _ (power_pos194 (a n) second)
    simpa only [mul_one] using cut 1 _ zero_le_one
      ((mul_le_mul_of_nonneg_left size (pow_nonneg cp L)).trans_eq (mul_one _).symm)
  constructor
  · apply applyBound x (hx.1.trans (le_mul_of_one_le_left dp (by linarith)))
    exact fun e z i c => (read s x hx h e (Equiv.refl _) (shift192 n (m n) z) i c).1
  apply applyBound (driftLeg (W n s) h x) _ (fun e z i c =>
    (read s x hx h e (Equiv.refl _) (shift192 n (m n) z) i c).2)
  have e := coeff_of_square (x:=leg194 (energyDriftMatrix (W n s))ᵀ h x) (y:=x)
    (norm_nonneg _) (leg_mass194 _ h x)
  refine (div_le_div_of_nonneg_right e (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul ((bound s).trans (by linarith)) hx.1 (layer_size_nonneg _) (by positivity)

/-- Keep the differentiated leg in the square sum, also for
rectangular blocks projecting to lower degrees. -/
theorem slices_same220 (dp : 0≤D) (j : ℕ) (second : Bool) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      stack194 (fun i => layerSize (multi194 p (a n) s j second (headSlices x i)))≤
        power194 second (ε n)*t := by
  let L := k+2
  let C := forwardCost ν 1
  have cp : 0≤C := zero_le_one.trans (forward_cost_one zero_le_one)
  obtain ⟨r,u,up,cut⟩ := cutoff194 (G:=C^L*D) (rate_pos194 p (j+L))
    (cost_pos194 (k:=j) (l:=L) p) (pow_nonneg cp (L-2)) tp
  filter_upwards [reads_same220 p a k dp _ (chart194 (m:=m) p a) up] with n read
  intro s x hx
  refine (slice_board194 p (a n) s j second r x up.le
    (fun e z i c => (read s x hx 0 e (Equiv.refl _) (shift192 n (m n) z) i c).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (power_pos194 (a n) second)
  simpa only [mul_one] using cut 1 _ zero_le_one
    ((mul_le_mul_of_nonneg_left hx.1 (pow_nonneg cp L)).trans_eq (mul_one _).symm)

end
end SlabHeat3D.EulerSum
