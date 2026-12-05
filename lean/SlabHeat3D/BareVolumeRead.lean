import SlabHeat3D.BareInfinitePair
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

local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- Both actual correlations now have separate size-first limits.
The time integral is also passed separately, so the upper endpoint
can be estimated in the dual norm as required by (79). -/
def BareVolumeRead (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ) (F : Entries) (f : Fn) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    let a := fun j => scalarPolynomial (bareRayModes F j)
    BareTimePass L (fun j n t => bareWorkPair ν h (a j) X t n (m n))
      (fun j => bareInfiniteWork ν h (a j) X) (bareInfiniteWork ν h f X) ∧
    BareTimePass L (fun j n t => bareEndpointPair ν h (a j) X t n (m n))
      (fun j => bareInfiniteEndpoint ν h (a j) X) (bareInfiniteEndpoint ν h f X) ∧
    IntegrableOn (bareInfiniteWork ν h f X) (Ioc 0 L) ∧
    bareInfiniteEndpoint ν h f X 0=0 ∧
    (∫ k : SlabWave,h (X,k)*(∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw)=
      -(∫ t in Ioc 0 L,bareInfiniteWork ν h f X t)+bareInfiniteEndpoint ν h f X L

theorem bare_volume_read (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop)
    {F : Entries} {f : Fn}
    (h : RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) : BareVolumeRead m ν L F f := by
  have q := bare_parts_limit hν p (bare_ray_limit hν p hm h)
  unfold BarePartsLimit at q
  dsimp only at q
  unfold BareVolumeRead
  filter_upwards [q,bare_right_slice hν (bare_ray_branches h)] with X v u
  intro ι fi T
  dsimp only
  obtain ⟨w,e⟩ := bare_physical_pass hν hm u T
  obtain ⟨s,i,t⟩ := bare_time_integral w
  refine ⟨w,e,i,?_,?_⟩
  · have z (j) := e.size j 0 ⟨le_rfl,p⟩
    simp_rw [bare_endpoint_zero hν] at z
    apply tendsto_nhds_unique (e.input 0 ⟨le_rfl,p⟩)
    exact tendsto_const_nhds.congr (fun j => tendsto_nhds_unique tendsto_const_nhds (z j))
  · apply tendsto_nhds_unique (v T).2
    refine (t.neg.add (e.input L ⟨p,le_rfl⟩)).congr (fun j => ?_)
    exact tendsto_nhds_unique (((s j).2.neg).add (e.size j L ⟨p,le_rfl⟩)) ((v T).1 j)

theorem bare_face_volume (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    BareVolumeRead m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) := by
  apply bare_volume_read hν p hm
  rw [←ray_face_branch]
  exact ray_face_input hν ℓ η L

theorem bare_packet_volume (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    BareVolumeRead m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  bare_volume_read hν p hm (ray_bulk_input hν hb η L g)

end
end SlabHeat3D
