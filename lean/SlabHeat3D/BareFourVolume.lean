import SlabHeat3D.BareFourGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

private theorem approximate {f : Fn} (c : Continuous (fun k : SlabWave => f (X,k)))
    {K : ℝ} (p : 0≤K) (h : ∀ k : SlabWave,‖f (X,k)‖+1≤K) :
    ∃ P : ℕ → SpatialPolynomial,
      SliceControl X K (fun j => bareScalarBlock (P j)) f ∧
      ∀ j n M : ℕ,∀ [NeZero M],SliceComparison K (1/((j:ℝ)+1))
        (bareGridBoard (n:=n) (M:=M) X f) (bareGridBoard X (bareScalarBlock (P j))) := by
  let F := fun (z : PacketPoint) (_ _ : Bool) => f (X,z.2)
  choose P b using fun j : ℕ => spatial_density F (fun _ _ => c.comp continuous_snd)
    (fun _ => rfl) (by positivity : 0<1/((j:ℝ)+1))
  have e (j : ℕ) (k : SlabWave) : ‖f (X,k)-bareScalarBlock (P j) (X,k)‖≤1/((j:ℝ)+1) :=
    b j (X,k) false false
  have u (j : ℕ) (k : SlabWave) : ‖bareScalarBlock (P j) (X,k)‖≤K := by
    have a := norm_add_le (f (X,k)) (bareScalarBlock (P j) (X,k)-f (X,k))
    rw [add_sub_cancel,norm_sub_rev] at a
    exact a.trans ((add_le_add le_rfl ((e j k).trans
      ((div_le_one (by positivity)).mpr (by simp)))).trans (h k))
  have t (k : SlabWave) : Tendsto (fun j => bareScalarBlock (P j) (X,k)) atTop (𝓝 (f (X,k))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (norm_sub_rev _ _).trans_le (e j k)) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨P,wave_slice p (fun j => ?_) u (Eventually.of_forall t),fun j _ _ _ =>
    bare_grid_comparison p (by positivity) (fun k => by linarith [h k]) (u j) (e j)⟩
  exact (slab_symbol_continuous (P j).terms false false).comp (continuous_const.prodMk continuous_id)

/-- Remove the same four finite translations on both sides. The grid
error is uniform in the two dimensions. The limiting comparison uses
the square norm at X, with no average over the slow position. -/
theorem bare_grid_four_limit (hm : Tendsto m atTop atTop) {a b c d : Fn}
    (ha : Continuous (fun k : SlabWave => a (X,k))) (hb : Continuous (fun k : SlabWave => b (X,k)))
    (hc : Continuous (fun k : SlabWave => c (X,k))) (hd : Continuous (fun k : SlabWave => d (X,k))) :
    Tendsto (fun n => bareGridFour X a b c d n (m n)) atTop (𝓝 (localFour a b c d X)) := by
  obtain ⟨A,u⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,v⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨C,w⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,y⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  let K := |A|+|B|+|C|+|D|+1
  have p : 0≤K := by unfold K; positivity
  obtain ⟨P,i,e⟩ := approximate ha p (fun k => by unfold K; linarith [u k trivial,le_abs_self A,abs_nonneg B,abs_nonneg C,abs_nonneg D])
  obtain ⟨Q,j,f⟩ := approximate hb p (fun k => by unfold K; linarith [v k trivial,le_abs_self B,abs_nonneg A,abs_nonneg C,abs_nonneg D])
  obtain ⟨R,l,g⟩ := approximate hc p (fun k => by unfold K; linarith [w k trivial,le_abs_self C,abs_nonneg A,abs_nonneg B,abs_nonneg D])
  obtain ⟨S,o,h⟩ := approximate hd p (fun k => by unfold K; linarith [y k trivial,le_abs_self D,abs_nonneg A,abs_nonneg B,abs_nonneg C])
  have err : Tendsto (fun r : ℕ => 4*(K^3*(1/((r:ℝ)+1)))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K^3)).const_mul 4
  apply Metric.tendsto_nhds.mpr
  intro δ t
  have q : 0<δ/3 := by positivity
  obtain ⟨r,z,bound⟩ := ((err.eventually (gt_mem_nhds q)).and
    (Metric.tendsto_nhds.mp (local_four_limit i j l o).1 _ q)).exists
  filter_upwards [Metric.tendsto_nhds.mp (bare_scalar_four_limit hm (P r) (Q r) (R r) (S r) X) _ q]
    with n hn
  have diff := four_mean_difference (e r n (m n)) (f r n (m n)) (g r n (m n)) (h r n (m n))
  change 4*(K^3*(1/((r:ℝ)+1)))<δ/3 at z
  have k := diff.trans_lt z
  rw [←dist_eq_norm] at k
  unfold bareGridFour at hn ⊢
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add k hn) bound).trans_eq (by ring))

end
end SlabHeat3D
