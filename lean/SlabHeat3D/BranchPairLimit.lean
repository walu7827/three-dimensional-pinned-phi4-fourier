import SlabHeat3D.BranchHS
import SlabHeat3D.MovingCellSample
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι] {a : PacketPoint → ℂ} {P : ι → SlabMode}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- R12 §5, the full complex normalized HS pairing. The cell average
and the packet overlap are taken on the same moving grid. -/
theorem branch_pair_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (ha : Continuous a)
    (hp : ∀ x,x.1 ∈ Icc (0:ℝ) 1 → slabSymbol P x=branchMatrix a x) :
    Tendsto (fun n => normalizedHSPair (slabQuantize (M:=m n) P)
      (packetMatrix (wrappedWindow g n) (packetSample a)))
      atTop (𝓝 ((2*symbolEnergy a:ℝ):ℂ)) := by
  obtain ⟨G,hG⟩ := packet_symbol_bounded ha
  obtain ⟨C,hC⟩ := polynomial_overlap_bound P
  let F := fun n (q : FrameSpace) (s : Bool) =>
    packetSample a (frameLabel n (m n) q s)*
      packetOverlap (wrappedWindow g n) (slabQuantize P) (frameLabel n (m n) q s)
  have i (n : ℕ) : Integrable (fun q => ∑ s,F n q s) frameLaw := by
    have h := (packet_sample_cont (n:=n) (M:=m n) ha).mul
      (packet_overlap_cont (wrappedWindow g n) (slabQuantize P))
    exact (frame_average_integral h).1
  have b : ∀ᶠ n in atTop,∀ᵐ q ∂frameLaw,‖∑ s,F n q s‖≤2*(G*C) := by
    filter_upwards [wrapped_unit g hg] with n hn
    apply ae_of_all
    intro q
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => G*C) (fun s _ => ?_)).trans_eq
    · simp [two_mul]
    · rw [show F n q s=_*_ from rfl,norm_mul]
      have l := packet_sample_bound hG (frameLabel n (m n) q s)
      exact mul_le_mul l (hC n (m n) _ hn _) (norm_nonneg _) ((norm_nonneg _).trans l)
  have t : ∀ᵐ q ∂frameLaw,Tendsto (fun n => ∑ s,F n q s) atTop
      (𝓝 ((matrixEnergyDensity (branchMatrix a) q:ℝ):ℂ)) := by
    filter_upwards [packet_sample_limit hm ha,polynomial_overlap_limit g hg hm hp] with q l r
    have h := tendsto_finset_sum Finset.univ (fun s _ => (l s).mul (r s))
    simpa only [F,branch_energy_density,branchPower,Fintype.sum_bool,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_add] using h
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(G*C))
    (Eventually.of_forall fun n => (i n).aestronglyMeasurable) b (integrable_const _) t
  rw [integral_complex_ofReal] at h
  rw [←(branch_hs_limit g hg hm ha hp).1]
  exact h.congr (fun n => (packet_hs_pair _ _ (packet_sample_cont ha)).symm)

end
end SlabHeat3D
