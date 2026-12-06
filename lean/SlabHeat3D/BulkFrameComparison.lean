import SlabHeat3D.EndpointTimeRead
import SlabHeat3D.FaceHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

variable {ι : Type*} [Fintype ι]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}

/-- The (51) frame comparison used in (113). At this stage the
time integral has already been taken in the vector estimate. -/
theorem bulk_frame_comparison (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) {C : ℝ}
    (bound : ∀ᶠ n in atTop,∀ v,cLength (fun i => ∑ j,A n i j*v j)≤C*cLength v)
    (f : PacketPoint → Bool → ℂ)
    (read : ∀ᵐ q ∂frameLaw,∀ s,Tendsto (fun n => cLength (packetResidual (A n)
      (f (framePoint q) s) (slabPacket (wrappedWindow g n) (frameLabel n (m n) q s))))
      atTop (𝓝 0)) (P : ι → SlabMode) :
    Integrable (matrixEnergyDensity (faceSymbolDifference f P)) frameLaw ∧
    Tendsto (fun n => normalizedHSSq (fun i j => A n i j-slabQuantize P i j))
      atTop (𝓝 (matrixSymbolEnergy (faceSymbolDifference f P))) := by
  obtain ⟨D,_,d⟩ := slab_quantize_bound P
  apply frame_hs_limit (wrappedWindow g) _ (wrapped_unit g hg) (C := 2*(C+D)^2)
  · filter_upwards [bound,wrapped_unit g hg] with n h u
    intro q
    apply (sum_le_sum (g := fun _ => (C+D)^2) (fun s _ => ?_)).trans_eq
    · simp [two_mul]
    · let v := slabPacket (wrappedWindow g n) (frameLabel n (m n) q s)
      have e : cLength v=1 := by unfold cLength v; rw [packet_unit u,Real.sqrt_one]
      rw [←c_length_sq]
      apply pow_le_pow_left₀ (coeff_nonneg _)
      simp only [packetRow,sub_mul,sum_sub_distrib]
      have t := (coeff_sub _ _).trans (add_le_add (h v) (d n (m n) v))
      rw [e,mul_one,mul_one] at t
      exact t
  · filter_upwards [frame_grid_limit hm,read] with q l r
    apply packet_symbol_mass_limit g hg (fun n => cellIndex (n+1) q.2.1)
      (fun n => cellFace (m n) q) q.1 (faceSymbolDifference f P (framePoint q))
    intro s
    have h := (r s).add (polynomial_packet_limit g hg l.1 l.2.1 l.2.2.1 l.2.2.2 s q.1 P)
    rw [zero_add] at h
    apply squeeze_zero (fun _ => coeff_nonneg _) _ h
    intro n
    apply le_trans _ (coeff_sub _ _)
    apply le_of_eq
    congr 1
    funext a
    unfold faceSymbolDifference
    rw [symbol_packet_difference]
    simp only [Pi.sub_apply,packetResidual,packetRow,Pi.smul_apply,smul_eq_mul,
      sub_mul,sum_sub_distrib,frameLabel,framePoint]
    ring

end
end SlabHeat3D
