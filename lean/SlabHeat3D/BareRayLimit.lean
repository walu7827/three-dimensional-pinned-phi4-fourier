import SlabHeat3D.BareRayRead
import SlabHeat3D.BareForceLimit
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

/-- One exceptional set of positions for all short times and tests.
In particular no values of the discontinuous ray on the grid are used. -/
theorem bare_ray_limit (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop)
    {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (h : RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    BareRayRead m ν L F f := by
  have a := bare_wave_time (bare_ray_input_limit h)
  have b := bare_wave_time (ray_short_polar (ray_short_output hν (bare_ray_branches h)))
  unfold BareRayRead
  dsimp only
  filter_upwards [ray_cell_interior,a,b] with X hx u v
  have x : X ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  refine ⟨u.1 0 ⟨le_rfl,p⟩,v.1,v.2,?_⟩
  intro ι fi T j
  exact ⟨fun t ht => bare_force_limit hν ht.1 x hm T (bareRayModes F j),
    bare_integral_limit hν p x hm T (bareRayModes F j)⟩

/-- The original face input of R13 (115), with the same positive
diagonal as face_ray_return. -/
theorem bare_face_limit (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    BareRayRead m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) := by
  apply bare_ray_limit hν p hm
  rw [←ray_face_branch]
  exact ray_face_input hν ℓ η L

/-- The reflected packet input of R13 (115), with the same positive
diagonal as packet_ray_return. -/
theorem bare_packet_limit (hν : 0<ν) (p : 0≤L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    BareRayRead m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  bare_ray_limit hν p hm (ray_bulk_input hν hb η L g)

end
end SlabHeat3D
