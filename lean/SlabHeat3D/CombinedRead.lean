import SlabHeat3D.ReturnInput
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
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "U" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
local notation "ρ" => referenceGibbs U

/-- The scalar in (110), evaluated on one Hessian at the original frequency. -/
def projectedSourceRead (V : Root) (c : Field n M) (ν e T ξ : ℝ) (A : Quad) :=
  sourceRead ν 1 e T ξ (highReturn V c A T ξ)

variable (hn : 0<n) (ht : 0≤T) (ξ : ℝ)
local notation "R" => projectedSourceRead U C₀ ν e T ξ
local notation "D(" A ")" => duhamelForce U C₀ T ξ (fourthWick U A)
local notation "L(" A ")" => fourthWick U (fullReturnHessian U A T ξ)

include hn ht in
theorem return_read_add {A F : Quad} (a : ReturnInput A) (b : ReturnInput F) :
    R (A+F)=R A+R F := by
  have h := fourth_projection_add (fourth_full_projection p he s a.1 T ξ)
    (fourth_full_projection p he s b.1 T ξ)
  rw [←combined_force_add] at h
  have v := combined_two_unique p he s (fourth_full_projection p he s (a.add b).1 T ξ) h
  rw [fourth_wick_add] at v
  have d (G : Quad) : D(G) ∈ phasePolys n M 6 :=
    (duhamel_force_average p he s T ξ (wick_tensor_mem U ρ (halfSlots G))).1
  have l (G : Quad) : L(G) ∈ phasePolys n M 2 := wick_tensor_mem _ _ _
  unfold projectedSourceRead
  simp only [high_return_read p he s hn ht]
  rw [v,combined_force_add,(oscillatory_reads p he hn ht ξ).add (d A) (d F),
    (oscillatory_reads p he hn ht ξ).add (l A) (l F)]
  abel

include hn ht in
theorem return_read_scale {A : Quad} (a : ReturnInput A) (z : ℂ) :
    R (z • A)=z*R A := by
  have h := fourth_projection_scale z (fourth_full_projection p he s a.1 T ξ)
  rw [←combined_force_scale] at h
  have v := combined_two_unique p he s (fourth_full_projection p he s (a.scale z).1 T ξ) h
  rw [fourth_wick_scale] at v
  unfold projectedSourceRead
  simp only [high_return_read p he s hn ht]
  rw [v,combined_force_scale,source_read_smul,source_read_smul,mul_sub]

include hn ht in
theorem return_read_zero : R 0=0 := by
  simpa only [zero_smul,zero_mul] using
    return_read_scale p he s hn ht ξ (ReturnInput.zero (n:=n) (M:=M)) 0

end
end SlabHeat3D
