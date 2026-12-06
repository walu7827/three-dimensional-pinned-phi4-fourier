import SlabHeat3D.ReturnSplit
import SlabHeat3D.SourceFrequencyBrackets
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

variable {n M : ℕ} [NeZero M] {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
local notation "Ph" => Phase n M
local notation "U" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
local notation "ρ" => referenceGibbs U

/-- Symmetry and mirror sign required by the two projections in (110). -/
def ReturnInput (A : Quad) : Prop :=
  (∀ i j,A i j=A j i) ∧ (∀ i j,A (packetMirror i) (packetMirror j)= -A i j)

omit [NeZero M] in
theorem ReturnInput.zero : ReturnInput (0 : Quad) :=
  ⟨fun _ _ => rfl,by simp⟩

omit [NeZero M] in
theorem ReturnInput.add {A D : Quad} (a : ReturnInput A) (b : ReturnInput D) :
    ReturnInput (A+D) :=
  ⟨fun i j => congrArg₂ (·+·) (a.1 i j) (b.1 i j),fun i j => by
    simp only [Pi.add_apply,a.2,b.2,neg_add]⟩

omit [NeZero M] in
theorem ReturnInput.scale {A : Quad} (a : ReturnInput A) (z : ℂ) :
    ReturnInput (z • A) :=
  ⟨fun i j => congrArg (z*·) (a.1 i j),fun i j => by
    simp only [Pi.smul_apply,smul_eq_mul,a.2,mul_neg]⟩

theorem combined_two_unique {f : Ph → ℂ} {A D : Quad}
    (a : IsHarmonicTwo U f (fourthWick U A)) (b : IsHarmonicTwo U f (fourthWick U D)) :
    fourthWick U A=fourthWick U D := by
  have h (L : ComplexSlots J 2) :
      energyAppellTensor U ρ L ∈ orthogonalTests ρ (fourthWick U A-fourthWick U D) := by
    apply return_ortho_swap
    have v := Submodule.sub_mem _ (b.2 L) (a.2 L)
    rwa [sub_sub_sub_cancel_left] at v
  apply sub_eq_zero.mp
  apply return_reference_zero p he s
  · exact (energy_tensor_growth _ _ _).1.continuous.sub (energy_tensor_growth _ _ _).1.continuous
  · exact Submodule.sub_mem _ (h (halfSlots A)) (h (halfSlots D))

variable (T ξ : ℝ)
local notation "D(" A ")" => duhamelForce U C₀ T ξ (fourthWick U A)

theorem combined_force_add (A F : Quad) : D(A+F)=D(A)+D(F) := by
  have a := wick_tensor_mem U ρ (halfSlots A)
  have b := wick_tensor_mem U ρ (halfSlots F)
  funext x
  have r : ReadsPolys 6 (fun f : Ph → ℂ => f x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have i := ((duhamel_force_average p he s T ξ a).2 _ r).1
  have j := ((duhamel_force_average p he s T ξ b).2 _ r).1
  rw [fourth_wick_add]
  refine Eq.trans (integral_congr_ae ?_) (integral_add i j)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have q := (((r.force (k:=4) C₀).harmonic p he s ht.1.le).force (k:=2) C₀).add a b
  exact (congrArg (portPhase ξ t * ·) q).trans (mul_add _ _ _)

theorem combined_force_scale (A : Quad) (z : ℂ) : D(z • A)=z • D(A) := by
  rw [fourth_wick_scale]
  funext x
  have r : ReadsPolys 6 (fun f : Ph → ℂ => f x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  unfold duhamelForce
  rw [Pi.smul_apply,smul_eq_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have q := (((r.force (k:=4) C₀).harmonic p he s ht.1.le).force (k:=2) C₀).scale
    (wick_tensor_mem U ρ (halfSlots A)) z
  exact (congrArg (portPhase ξ t * ·) q).trans (mul_left_comm _ _ _)


end
end SlabHeat3D
