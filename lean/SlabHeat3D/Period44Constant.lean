import SlabHeat3D.Period44Approx
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}

/-- Each fixed truncation has one diagonal value, independent of the
site and of both periods once distinct displacements are separated. -/
theorem walk44_diagonal (ν : ℝ) (k : ℕ) :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)],Tendsto m atTop atTop →
      ∀ᶠ n in atTop,∀ i : Site n (m n),positionLead44 (paths44 ν k) i i=(d:ℂ) := by
  have h := fixed44_paths ν k
  obtain ⟨d,r⟩ := fixed44_diagonal (fixed44_mul h (fixed44_mul (fixed44_cube h) h))
  refine ⟨6*d,?_⟩
  intro m _ hm
  filter_upwards [r m hm] with n a i
  simp only [positionLead44,Matrix.of_apply,a i]

theorem walk44_constant (p : 0<ν) :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)],Tendsto m atTop atTop →
      Tendsto (fun n => diagonalError44 (positionLead44 (barePeriodic ν n (m n))⁻¹) d)
        atTop (𝓝 0) := by
  choose c hc using walk44_diagonal ν
  have b (k) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop) :
      ∀ᶠ n in atTop,diagonalError44 (positionLead44 (barePeriodic ν n (m n))⁻¹) (c k)≤
        walkError44 ν k := by
    filter_upwards [hc k m hm] with n z
    unfold diagonalError44
    have g := period44_diagonal (positionLead44 (barePeriodic ν n (m n))⁻¹) (positionLead44 (paths44 ν k))
    simp_rw [z] at g
    exact g.trans (period44_product (walk44_approx p k))
  have pair (i j : ℕ) : |c i-c j|≤walkError44 ν i+walkError44 ν j := by
    have hm : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
    obtain ⟨n,a,h⟩ := ((b i _ hm).and (b j _ hm)).exists
    exact (diagonal44_separate _ _ _).trans (add_le_add a h)
  have t := walk44_small p
  have q : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro δ pos
    obtain ⟨N,h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos pos)))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact (pair i j).trans_lt ((add_lt_add (h i hi) (h j hj)).trans_eq (add_halves δ))
  obtain ⟨d,lim⟩ := cauchySeq_tendsto_of_complete q
  refine ⟨d,?_⟩
  intro m _ hm
  apply Metric.tendsto_nhds.mpr
  intro δ pos
  have u := t.add (lim.sub_const d).abs
  rw [sub_self,abs_zero,add_zero] at u
  obtain ⟨k,hk⟩ := (u.eventually (gt_mem_nhds pos)).exists
  filter_upwards [b k m hm] with n h
  let A := positionLead44 (barePeriodic ν n (m n))⁻¹
  have a : 0≤diagonalError44 A d :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (coeff_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg a]
  have w := diagonal44_compare A A (c k) d
  have z : rowGap (slabVolume n (m n)) A A=0 := by simp [rowGap,rowHS,cLength,cMass]
  rw [z,zero_add] at w
  exact (w.trans (add_le_add h le_rfl)).trans_lt hk

end
end SlabHeat3D.EulerSum
