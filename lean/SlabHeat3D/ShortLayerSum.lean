import SlabHeat3D.ShortLayerSchedule
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

/-- The right side of R20 (179) with constants retained at each
layer. Here k=m+1 and the final power is sqrt U times q^m. -/
def shortCost (c H δ : ℝ) (m n : ℕ) :=
  let z := shortRatio δ n
  let q := H*z
  layerFactor c 1*q+
    (∑ i ∈ range m,layerFactor c (i+2)*(z*q^i+(13+z+q)*q^(i+1)))+
    layerFactor c (m+2)*(H^m*(n:ℝ)^((1-δ)/2-δ/4*m))

theorem short_cost_bound (T c : ℝ) (m : ℕ) {n : ℕ} (hn : 0<n) {δ H ε D a : ℝ}
    (pos : 0<δ) (he : 0≤ε) (scale : ε*Real.sqrt n≤H)
    (size : D≤Real.sqrt (shortEnd δ n)) (ha : a≤13) :
    macroSumCost c ε (shortWindows T (shortDuration δ n)) a D (m+1)≤shortCost c H δ m n := by
  obtain ⟨d,q,e⟩ := short_factors hn pos he scale size
  have zp : 0≤shortRatio δ n := by unfold shortRatio; positivity
  have qp := (show 0≤ε*Real.sqrt (shortDuration δ n) by positivity).trans q
  unfold macroSumCost shortCost
  simp only [Nat.add_sub_cancel,short_product,shortWindows]
  rw [←short_final_power hn δ H m]
  apply add_le_add (add_le_add _ (sum_le_sum ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul size
      (pow_le_pow_left₀ (by positivity) q _) (by positivity) (Real.sqrt_nonneg _))
      (layer_factor_pos _ _).le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e (layer_factor_pos _ _).le
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (layer_factor_pos _ _).le
    exact add_le_add (mul_le_mul d (pow_le_pow_left₀ (by positivity) q _)
      (by positivity) zp) (mul_le_mul (add_le_add (add_le_add ha d) e)
        (pow_le_pow_left₀ (by positivity) q _) (by positivity) (by positivity))

theorem short_cost_zero (c H : ℝ) {δ : ℝ} (hd : 0<δ) {m : ℕ}
    (depth : (1-δ)/2<δ/4*m) : Tendsto (shortCost c H δ m) atTop (𝓝 0) := by
  have z := short_ratio_zero hd
  have q : Tendsto (fun n => H*shortRatio δ n) atTop (𝓝 0) := by
    simpa using z.const_mul H
  have e := negative_power_zero (sub_neg.mpr depth)
  have f (i : ℕ) : Tendsto (fun n => layerFactor c (i+2)*
      (shortRatio δ n*(H*shortRatio δ n)^i+
        (13+shortRatio δ n+H*shortRatio δ n)*(H*shortRatio δ n)^(i+1))) atTop (𝓝 0) := by
    simpa using (((z.mul (q.pow i)).add
      ((((tendsto_const_nhds (x:=(13:ℝ))).add z).add q).mul (q.pow (i+1)))).const_mul
        (layerFactor c (i+2)))
  simpa [shortCost] using (((q.const_mul (layerFactor c 1)).add
    (tendsto_finset_sum (range m) (fun i _ => f i))).add
      ((e.const_mul (H^m)).const_mul (layerFactor c (m+2))))

end
end SlabHeat3D
