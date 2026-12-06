import SlabHeat3D.PacketSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle
local notation "μ" => packetMeasure n M
variable {u : Fin (n+1) → ℂ}

variable {g : PacketPoint → ℂ}

theorem branch_energy_cont (hg : Continuous g) :
    Continuous (fun k => cubeEnergy (g ∘ branchPoint true k)) := by
  simp only [cubeEnergy,Function.comp_def,branchPoint,if_true]
  fun_prop

theorem packet_sample_energy (hg : Continuous g) :
    (∫ z : Ω,‖packetSample g z‖^2 ∂μ)≤slabVolume n M*(2*symbolEnergy g) := by
  have i : Integrable (fun z : Ω => ‖packetSample g z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (packet_sample_cont hg).aestronglyMeasurable).mp
      (packet_mem (packet_sample_cont hg))
  let f := fun k => cubeEnergy (g ∘ branchPoint true k)
  have c : Continuous f := branch_energy_cont hg
  have a : Integrable f waveHaar := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Integrable (fun k => f (-k)) waveHaar :=
    (c.comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : (∫ k,f (-k) ∂waveHaar)=∫ k,f k ∂waveHaar := by
    unfold waveHaar
    exact integral_neg_eq_self f _
  unfold packetMeasure at i ⊢
  rw [integral_prod_symm _ i]
  apply (integral_mono_of_nonneg (Eventually.of_forall fun k => integral_nonneg fun _ => sq_nonneg _)
    ((a.add b).const_mul (slabVolume n M)) ?_).trans_eq
  · simp only [Pi.add_apply,integral_const_mul,integral_add a b,e,two_mul]
    rfl
  · filter_upwards with k
    rw [integral_count]
    exact packet_sample_square hg k

/-- R12 §5 on the two branches of an already mirror-odd symbol,
as used in R13 (111). Symmetrization also enforces the real convention. -/
def packetHessian (u : N → ℂ) (g : PacketPoint → ℂ) : J → J → ℂ :=
  packetOdd (packetMatrix u (packetSample g))

theorem packet_hessian_bound (hu : cMass u=1) (hg : Continuous g) {G : ℝ} (gp : 0≤G)
    (h : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖g x‖≤G) :
    PairBound (packetHessian (M:=M) u g) G :=
  packet_odd_bound (packet_matrix_bound hu gp (packet_mem (packet_sample_cont hg))
    (Eventually.of_forall (packet_sample_bound h)))

/-- Squared normalized Hilbert–Schmidt estimate in R12 §5, with
both branches and the physical volume (n+1)M². -/
theorem packet_hessian_hs (hu : cMass u=1) (hg : Continuous g) :
    (∑ a : J,cMass (packetHessian u g a))/slabVolume n M≤2*symbolEnergy g := by
  rw [div_le_iff₀ slab_volume_pos,mul_comm]
  exact (packet_odd_hs _).trans ((packet_matrix_hs hu (packet_mem
    (packet_sample_cont hg))).trans (packet_sample_energy hg))

end
end SlabHeat3D
