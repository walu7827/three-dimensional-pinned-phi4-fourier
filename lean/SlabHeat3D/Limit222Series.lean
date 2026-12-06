import SlabHeat3D.Limit222Extract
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

/-- Take the board limit along one subsequence, then remove the fixed
truncation. Only the coefficient C from the clock survives. -/
theorem series222 {z : ℕ → ℝ} {x y : ℕ → ℕ → ℝ} {d q : ℕ → ℝ} {C : ℝ}
    (zp : ∀ n,0≤z n) (xp : ∀ n i,0≤x n i) (dp : ∀ i,0≤d i)
    (cp : 0≤C) (sq : Summable (fun i => d i*q i))
    (bx : ∀ i,∀ᶠ n in atTop,x n i≤q i)
    (by' : ∀ i,∃ b,∀ᶠ n in atTop,|y n i|≤b)
    (cut : ∀ t : ℝ,0<t → ∀ᶠ J : ℕ in atTop,∀ᶠ n in atTop,
      z n≤t+C*(∑ i ∈ range J,d i*x n i)) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 (limsup z atTop)) ∧
      ∃ N L : ℕ → ℝ,(∀ i,0≤N i ∧ Tendsto (fun n => x (φ n) i) atTop (𝓝 (N i)) ∧
        Tendsto (fun n => y (φ n) i) atTop (𝓝 (L i))) ∧
      Summable (fun i => d i*N i) ∧ limsup z atTop≤C*(∑' i,d i*N i) := by
  obtain ⟨J,h⟩ := (cut 1 zero_lt_one).exists
  have b : ∀ᶠ n in atTop,z n≤1+C*(∑ i ∈ range J,d i*q i) := by
    filter_upwards [h,(eventually_all_finset (range J)).mpr (fun i _ => bx i)] with n u v
    exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (v i hi) (dp i)) cp))
  obtain ⟨ψ,m,t⟩ := peak222 zp b
  have e (i) : ∃ r : ℝ,0≤r ∧ ∀ᶠ n in atTop,|x (ψ n) i|≤r ∧ |y (ψ n) i|≤r := by
    obtain ⟨v,a⟩ := by' i
    refine ⟨max 0 (max (q i) v),le_max_left ..,?_⟩
    filter_upwards [m.tendsto_atTop.eventually (bx i),m.tendsto_atTop.eventually a] with n u w
    rw [abs_of_nonneg (xp ..)]
    exact ⟨u.trans ((le_max_left ..).trans (le_max_right ..)),
      w.trans ((le_max_right ..).trans (le_max_right ..))⟩
  obtain ⟨φ,r,N,L,s⟩ := common222 (x:=fun n => x (ψ n)) (y:=fun n => y (ψ n)) e
  have mono := m.comp r
  have hz := t.comp r.tendsto_atTop
  have np (i) := ge_of_tendsto (s i).1 (Eventually.of_forall (fun n => xp (ψ (φ n)) i))
  have nq (i) := le_of_tendsto (s i).1 (mono.tendsto_atTop.eventually (bx i))
  have sm := Summable.of_nonneg_of_le (fun i => mul_nonneg (dp i) (np i))
    (fun i => mul_le_mul_of_nonneg_left (nq i) (dp i)) sq
  refine ⟨ψ ∘ φ,mono,hz,N,L,fun i => ⟨np i,s i⟩,sm,?_⟩
  apply le_of_forall_pos_le_add
  intro δ hp
  rw [add_comm]
  refine ge_of_tendsto ((sm.hasSum.tendsto_sum_nat.const_mul C).const_add δ) ?_
  filter_upwards [cut δ hp] with j h
  have lim := tendsto_finset_sum (range j) (fun i _ => (s i).1.const_mul (d i))
  exact le_of_tendsto_of_tendsto hz ((lim.const_mul C).const_add δ)
    (mono.tendsto_atTop.eventually h)

end
end SlabHeat3D.EulerSum
