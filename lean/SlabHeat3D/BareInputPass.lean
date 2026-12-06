import SlabHeat3D.BareContinuousCollision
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

open private shifted_power from SlabHeat3D.RemoveTimeDamping
local notation "Entries" => Bool → Bool → PacketPoint → ℂ

theorem bare_input_l2 {F : Entries} {f : Fn}
    (h : RayMatrixLimit 0 (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,∃ K : ℝ,SliceControl X K (fun j => scalarPolynomial (bareRayModes F j)) f := by
  filter_upwards [bare_slice_line (bare_ray_input_limit h)] with X a
  obtain ⟨K,p,b⟩ := a.bound
  have c j := (a.cont j).comp
    (continuous_const (y:=(0:ℝ)) |>.prodMk (continuous_const (y:=X) |>.prodMk
      (continuous_id (X:=SlabWave))))
  exact ⟨K,wave_slice p c (fun j => b j 0 ⟨le_rfl,le_rfl⟩)
    (a.limit.mono fun _ e => e 0 ⟨le_rfl,le_rfl⟩)⟩

theorem bare_input_work (p : 0<ν) {F : Entries} {f : Fn}
    (h : ∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),∀ t : ℝ,0≤t →
      Tendsto (fun j => bareInfiniteWork ν (scalarPolynomial T) (scalarPolynomial (bareRayModes F j)) X t)
        atTop (𝓝 (bareInfiniteWork ν (scalarPolynomial T) f X t)) := by
  have a := ae_all_iff.mpr (fun n : ℕ => bare_right_slice p (bare_ray_branches (h n)))
  filter_upwards [a] with X v
  intro ι fi T t ht
  obtain ⟨n,b⟩ := exists_nat_gt t
  have m : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  exact (bare_physical_pass p m (v n) T).1.input t ⟨ht,b.le⟩

theorem bare_input_integral (p : 0<ν) {h f : Fn} {a : ℕ → Fn}
    (u : Continuous (fun k : SlabWave => h (X,k)))
    (c : ∀ n,Continuous (fun k : SlabWave => a n (X,k)))
    {K : ℝ} (v : SliceControl X K a f)
    (w : ∀ t : ℝ,0≤t → Tendsto (fun j => bareInfiniteWork ν h (a j) X t) atTop
      (𝓝 (bareInfiniteWork ν h f X t))) :
    Tendsto (fun j => ∫ t in Ioi (0:ℝ),bareInfiniteWork ν h (a j) X t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ),bareInfiniteWork ν h f X t)) := by
  obtain ⟨C,cp,b⟩ := bare_pair_decay p
  obtain ⟨q,_,d,_⟩ := v
  have i := u.memLp_of_hasCompactSupport (μ:=waveLaw) (p:=2) (HasCompactSupport.of_compactSpace _)
  have z := (((shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C).mul_const
    ‖i.toLp _‖).mul_const K
  refine tendsto_integral_of_dominated_convergence _ (fun n => (bare_half_integrable p u (c n)).1)
    z (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (b t ht.le X h (a n) i (q n)).1.trans
      (mul_le_mul_of_nonneg_left (d n) (by have : 0≤t := ht.le; positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact w t ht.le

end
end SlabHeat3D
