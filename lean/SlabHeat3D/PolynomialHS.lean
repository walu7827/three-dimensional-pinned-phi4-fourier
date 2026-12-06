import SlabHeat3D.FrameDominated
import SlabHeat3D.FrameIterated
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι]

def matrixEnergyDensity (D : PacketPoint → Bool → Bool → ℂ) (q : FrameSpace) :=
  ∑ i,∑ j,‖D (framePoint q) i j‖^2

def matrixSymbolEnergy (D : PacketPoint → Bool → Bool → ℂ) :=
  ∫ q,matrixEnergyDensity D q ∂frameLaw

theorem matrix_energy_nonneg (D : PacketPoint → Bool → Bool → ℂ) : 0≤matrixSymbolEnergy D :=
  integral_nonneg fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem polynomial_mass_bound (P : ι → SlabMode) :
    ∃ C : ℝ,∀ n M : ℕ,∀ [NeZero M],∀ u : Fin (n+1) → ℂ,cMass u=1 →
      ∀ q,frameMass u (slabQuantize (M:=M) P) q≤C := by
  obtain ⟨C,_,h⟩ := slab_quantize_bound P
  refine ⟨2*C^2,?_⟩
  intro n M inst u hu q
  apply (sum_le_sum (g:=fun _ => C^2) (fun s _ => ?_)).trans_eq
  · simp [two_mul]
  · rw [←c_length_sq]
    apply pow_le_pow_left₀ (coeff_nonneg _)
    have t := h n M (slabPacket u (frameLabel n M q s))
    rw [show cLength (slabPacket u (frameLabel n M q s))=1 by
      rw [cLength,packet_unit hu,Real.sqrt_one],mul_one] at t
    exact t

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- R12 §5, the fixed finite-translation matrix's own normalized HS
square. No propagation hypothesis and no comparison of n with m n
are needed beyond growth of both mesh sizes. -/
theorem polynomial_hs_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (P : ι → SlabMode) :
    Integrable (matrixEnergyDensity (slabSymbol P)) frameLaw ∧
    Tendsto (fun n => normalizedHSSq (slabQuantize (n:=n) (M:=m n) P))
      atTop (𝓝 (matrixSymbolEnergy (slabSymbol P))) := by
  obtain ⟨C,c⟩ := polynomial_mass_bound P
  apply frame_hs_limit (wrappedWindow g) _ (wrapped_unit g hg) (C:=C)
  · filter_upwards [wrapped_unit g hg] with n hn
    exact c n (m n) _ hn
  · filter_upwards [frame_grid_limit hm] with q h
    exact polynomial_packet_mass_limit g hg h.1 h.2.1 h.2.2.1 h.2.2.2 q.1 P

end
end SlabHeat3D
