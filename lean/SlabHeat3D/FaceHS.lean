import SlabHeat3D.PolynomialHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
variable {f : PacketPoint → Bool → ℂ} {ι : Type*} [Fintype ι]

/-- Precisely the vector convergence (50) used below. The function f must
eventually be supplied by (45) and A by the true two-face operator (44).
The packet here is the original unwrapped vector with its centred carrier. -/
def FacePacketPropagation (g : 𝓢(ℝ, ℂ))
    (A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ)
    (f : PacketPoint → Bool → ℂ) : Prop :=
  ∀ X ∈ Ioo (0:ℝ) 1,∀ k : ℝ,Real.sin k≠0 → ∀ y z : WaveCircle,
    ∀ b : ∀ n,Fin (n+1),∀ p : ∀ n,Face (m n),
    Tendsto (fun n : ℕ => ((b n).val:ℝ)/n) atTop (𝓝 X) →
    Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y) →
    Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z) →
    ∀ s,Tendsto (fun n => cLength (packetResidual (A n) (f (X,(k:WaveCircle),y,z) s)
      (initialSlabPacket g (b n) (p n) s k))) atTop (𝓝 0)

def faceSymbolDifference (f : PacketPoint → Bool → ℂ) (P : ι → SlabMode)
    (x : PacketPoint) (i j : Bool) := polarSymbol (f x) i j-slabSymbol P x i j

/-- R6 after (51), for a single fixed polynomial. Walls and grazing
frequencies are removed only in the pointwise limit, never in the majorant. -/
theorem face_polynomial_hs_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (ha : ∀ᶠ n in atTop,PairBound (A n) (1/2))
    (h50 : FacePacketPropagation g A f) (P : ι → SlabMode) :
    Integrable (matrixEnergyDensity (faceSymbolDifference f P)) frameLaw ∧
    Tendsto (fun n => normalizedHSSq (fun a b => A n a b-slabQuantize P a b))
      atTop (𝓝 (matrixSymbolEnergy (faceSymbolDifference f P))) := by
  obtain ⟨C,c⟩ := face_polynomial_domination P
  apply frame_hs_limit (wrappedWindow g) _ (wrapped_unit g hg) (C:=C)
  · filter_upwards [ha,wrapped_unit g hg] with n h hn
    intro q
    exact c n (m n) _ hn _ h _ _ _
  · filter_upwards [frame_grid_limit hm,frame_nongrazing] with q h hk
    rcases q with ⟨w,X,y,z⟩
    obtain ⟨k,e,hs⟩ := hk
    change (k:WaveCircle)=w at e
    subst w
    exact face_polynomial_error_limit g hg h.1 h.2.1 h.2.2.1 h.2.2.2 k P _ ha
      (h50 X h.1 k hs (unitAngle y) (unitAngle z) _ _ h.2.1 h.2.2.1 h.2.2.2)

end
end SlabHeat3D
