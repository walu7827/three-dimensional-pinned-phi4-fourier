import SlabHeat3D.SourceFrameError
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

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {ι : Type*} [Fintype ι] (P : ι → SlabMode)
include hm hg

private theorem polynomial_error_ae (F : PacketPoint → Bool → ℂ) :
    ∀ᵐ q ∂frameLaw,Tendsto (fun n => sourceFrameError (M:=m n) (wrappedWindow g n)
      (slabQuantize P) F q) atTop (𝓝 (matrixEnergyDensity (faceSymbolDifference F P) q)) := by
  filter_upwards [frame_grid_limit hm] with q h
  let v := fun n s => packetResidual (slabQuantize P) (F (framePoint q) s)
    (slabPacket (wrappedWindow g n) (frameLabel n (m n) q s))
  have t := packet_symbol_mass_limit g hg (fun n => cellIndex (n+1) q.2.1)
    (fun n => cellFace (m n) q) q.1 (faceSymbolDifference F P (framePoint q))
    (fun n s => -(v n s))
  have a (s) := polynomial_packet_limit g hg h.1 h.2.1 h.2.2.1 h.2.2.2 s q.1 P
  have b : Tendsto (fun n => ∑ s,cMass (-(v n s))) atTop
      (𝓝 (matrixEnergyDensity (faceSymbolDifference F P) q)) := by
    apply t
    intro s
    refine (a s).congr fun n => ?_
    rw [show ∀ z : SlabCoord (Site n (m n)) → ℂ,cLength z=cLength (-z) from
      fun z => by simp [cLength,cMass]]
    congr 1
    funext i
    unfold faceSymbolDifference
    rw [symbol_packet_difference]
    simp only [v,frameLabel,framePoint,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      packetResidual,packetRow]
    ring
  simpa only [cMass,Pi.neg_apply,norm_neg] using b

/-- The other side of (51), now on the very frame used by the R12
test. Its limiting squared error is the same two-branch symbol energy. -/
theorem source_polynomial_error {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ) :
    let F := faceImpactSymbol ν ℓ η ℓ
    let E := fun n => sourceFrameError (M:=m n) (wrappedWindow g n) (slabQuantize P) F
    (∀ᶠ n in atTop,Integrable (E n) frameLaw) ∧
      Tendsto (fun n => ∫ q,E n q ∂frameLaw) atTop
        (𝓝 (matrixSymbolEnergy (faceSymbolDifference F P))) := by
  intro F E
  obtain ⟨C,_,h⟩ := slab_quantize_bound P
  have meas (n) : AEStronglyMeasurable (E n) frameLaw :=
    (source_error_measurable hν ℓ η _ _).aestronglyMeasurable
  have b : ∀ᶠ n in atTop,∀ᵐ q ∂frameLaw,‖E n q‖≤2*(C+1/2)^2 := by
    filter_upwards [wrapped_unit g hg] with n hn
    filter_upwards with q
    rw [Real.norm_of_nonneg (show 0≤E n q from source_error_nonneg _ _ _ _)]
    exact source_error_bound hν ℓ η hn _ (h n (m n)) q
  exact ⟨b.mono fun n hn => Integrable.of_bound (meas n) _ hn,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall meas) b
      (integrable_const _) (polynomial_error_ae hm g hg P F)⟩

end
end SlabHeat3D
