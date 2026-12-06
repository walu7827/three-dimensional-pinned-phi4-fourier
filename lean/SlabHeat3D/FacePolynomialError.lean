import SlabHeat3D.PacketSymbolLimit
import SlabHeat3D.FacePacketTransfer
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι]
variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}

/-- The pointwise integrand after R6 (51), conditional on the actual
propagation step (50) and with (44) used for the change of packet. -/
theorem face_polynomial_error_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (k : ℝ) (P : ι → SlabMode) (f : Bool → ℂ)
    {A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
    (ha : ∀ᶠ n in atTop,PairBound (A n) (1/2))
    (h50 : ∀ s,Tendsto (fun n => cLength (packetResidual (A n) (f s)
      (initialSlabPacket g (b n) (p n) s k))) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s,cMass (fun a => packetRow (wrappedWindow g n)
      (fun j => A n a j-slabQuantize P a j) ((b n,p n,s),(k:WaveCircle))))
      atTop (𝓝 (∑ i,∑ j,‖polarSymbol f i j-slabSymbol P (X,(k:WaveCircle),y,z) i j‖^2)) := by
  apply packet_symbol_mass_limit g hg b p (k:WaveCircle)
    (fun i j => polarSymbol f i j-slabSymbol P (X,(k:WaveCircle),y,z) i j)
  intro s
  have h := (face_packet_transfer g hg hx hb s k (f s) ha (h50 s)).add
    (polynomial_packet_limit g hg hx hb hy hz s (k:WaveCircle) P)
  rw [zero_add] at h
  apply squeeze_zero (fun _ => coeff_nonneg _) _ h
  intro n
  apply le_trans _ (coeff_sub _ _)
  apply le_of_eq
  congr 1
  funext a
  rw [symbol_packet_difference]
  simp only [Pi.sub_apply,packetResidual,packetRow,Pi.smul_apply,smul_eq_mul,
    sub_mul,sum_sub_distrib]
  ring

/-- A single fixed-polynomial majorant works on every cell, including
walls and grazing frequencies. No claim of uniformity in P is made. -/
theorem face_polynomial_domination (P : ι → SlabMode) :
    ∃ C : ℝ,∀ n M : ℕ,∀ [NeZero M],∀ u : Fin (n+1) → ℂ,cMass u=1 →
      ∀ A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ,PairBound A (1/2) →
      ∀ b : Fin (n+1),∀ p : Face M,∀ k : WaveCircle,
      (∑ s,cMass (fun a => packetRow u (fun j => A a j-slabQuantize P a j) ((b,p,s),k)))≤C := by
  obtain ⟨C,_,h⟩ := slab_quantize_bound P
  refine ⟨2*(1/2+C)^2,?_⟩
  intro n M inst u hu A ha b p k
  apply (sum_le_sum (g:=fun _ => (1/2+C)^2) (fun s _ => ?_)).trans_eq
  · simp [two_mul]
  · let v := slabPacket u ((b,p,s),k)
    have e : cLength v=1 := by
      unfold cLength v
      rw [packet_unit hu,Real.sqrt_one]
    rw [←c_length_sq]
    apply pow_le_pow_left₀ (coeff_nonneg _)
    simp only [packetRow,sub_mul,sum_sub_distrib]
    have t := (coeff_sub _ _).trans (add_le_add (packet_action_bound ha v) (h n M v))
    rw [e,mul_one,mul_one] at t
    exact t

end
end SlabHeat3D
