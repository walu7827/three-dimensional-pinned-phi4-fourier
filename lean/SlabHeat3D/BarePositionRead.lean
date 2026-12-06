import SlabHeat3D.BarePositionAction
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

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

/-- One joint A₃f for all real cutoffs, acting in k at fixed X. -/
def BarePositionRead (ν : ℝ) (p : 0<ν) (C : ℝ) (f : Fn) : Prop :=
  ∃ u : MemLp f 2 μ,∃ z : H,BarePositionAction ν p f z ∧
    ∀ L : ℝ,0≤L → ∃ d : MemLp (D ν L f) 2 μ,
      ‖d.toLp _+z‖≤C*(1+L)^(-(1:ℝ)/6)*‖u.toLp _‖

theorem bare_joint_read (p : 0<ν) {C : ℝ} (cp : 0<C) {f : Fn}
    {F : Bool → Bool → Fn}
    (h : ∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f))
    (a : ∀ L,0≤L → BareStrongRead ν p C L f) :
    BarePositionRead ν p C f := by
  have v := bare_ray_input_limit (h 0)
  have e : RayEntryLimit (fun j => scalarPolynomial (bareRayModes F j)) f := by
    obtain ⟨K,b,q⟩ := v.bound
    exact ⟨fun j => scalar_polynomial_cont (bareRayModes F j),⟨K,b,fun j => q j 0 ⟨le_rfl,le_rfl⟩⟩,
      v.limit.mono fun _ t => t 0 ⟨le_rfl,le_rfl⟩⟩
  have d (L) : MemLp (D ν L f) 2 μ :=
    bare_joint_mem (ray_short_time (ray_short_polar (ray_short_output p (h L))))
  obtain ⟨y,t,b⟩ := bare_position_limit p cp (bare_joint_mem e) d a
  exact ⟨bare_joint_mem e,-y,bare_position_action p d a t,fun L l => ⟨d L,by simpa only [sub_eq_add_neg] using b L l⟩⟩

theorem bare_physical_position (p : 0<ν) :
    ∃ C : ℝ,0<C ∧
      (∀ ℓ η : ℝ,BarePositionRead ν p C (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
      (∀ B : ℝ,0≤B → ∀ (η : ℝ) (g : C(PacketPoint,ℂ)),
        BarePositionRead ν p C (reflectedBulkSymbol ν B η g)) := by
  obtain ⟨C,cp,b⟩ := bare_physical_strong p
  refine ⟨C,cp,fun ℓ η => ?_,fun B hb η g => ?_⟩
  · refine bare_joint_read p cp (F:=faceMatrixEntry ν ℓ η ℓ) ?_
      (fun L l => (b L l).1 ℓ η)
    intro L
    rw [←ray_face_branch]
    exact ray_face_input p ℓ η L
  · exact bare_joint_read p cp (fun L => ray_bulk_input p hb η L g)
      (fun L l => (b L l).2 B hb η g)

end
end SlabHeat3D
