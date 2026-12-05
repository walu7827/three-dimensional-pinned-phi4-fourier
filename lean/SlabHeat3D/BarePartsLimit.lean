import SlabHeat3D.BareIntegratedParts
import SlabHeat3D.BareRayLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν L : ℝ}
local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- R13 (115) uses the time integral of (77). Substitute (78) and
remove the zero endpoint, first at each size. This is convergence of
the signed combination only. The separate infinite-volume estimates
and the large-L limit are still needed in (79) and (80). -/
def BarePartsLimit (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Entries) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    let p := fun j => scalarPolynomial (bareRayModes F j)
    let read := fun g => ∫ k : SlabWave,h (X,k)*
      (∫ s in Ioc 0 L,bareDiagonal ν (branchMatrix g) s (X,k)) ∂waveLaw
    (∀ j,Tendsto (fun n =>
      -(∫ s in Ioc 0 L,bareWorkPair ν h (p j) X s n (m n))+
        bareEndpointPair ν h (p j) X L n (m n)) atTop (𝓝 (read (p j)))) ∧
    Tendsto (fun j => read (p j)) atTop (𝓝 (read f))

theorem bare_parts_limit (hν : 0<ν) (p : 0≤L) {F : Entries} {f : PacketPoint → ℂ}
    (a : BareRayRead m ν L F f) : BarePartsLimit m ν L F f := by
  unfold BareRayRead at a
  dsimp only at a
  unfold BarePartsLimit
  filter_upwards [a] with X q
  intro ι fi T
  refine ⟨fun j => ?_,q.2.2.1.2 T⟩
  exact ((q.2.2.2 T j).2).congr (fun n => bare_integrated_parts hν _ _ X p)

theorem bare_face_parts_limit (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    BarePartsLimit m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) :=
  bare_parts_limit hν p (bare_face_limit hν p hm ℓ η)

theorem bare_packet_parts_limit (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    BarePartsLimit m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  bare_parts_limit hν p (bare_packet_limit hν p hm hb η g)

end
end SlabHeat3D
