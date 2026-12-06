import SlabHeat3D.Variance44Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

local notation "C₀" => hartreeProfile n M p zero_le_one a s
local notation "Quad" => J → J → ℂ
local notation "E" => energyAppellTensor U H (k:=4)

/-- Remove the sixth projection from the original high return in (110). -/
def fourthPart (V : Root) (c : Field n M) (A : Quad) (T ξ : ℝ) :=
  highReturn V c A T ξ-energyAppellTensor V (referenceGibbs V) (returnSixSlots V A T ξ)

def fourthRead (V : Root) (c : Field n M) (ν ε T ξ : ℝ) (A : Quad) :=
  sourceRead ν 1 ε T ξ (fourthPart V c A T ξ)

variable {T ξ : ℝ}
local notation "D(" A ")" => duhamelForce U C₀ T ξ (fourthWick U A)
local notation "Y(" A ")" => energyAppellTensor U H (returnSixSlots U A T ξ)
local notation "X(" A ")" => fourthPart U C₀ A T ξ
local notation "R(" A ")" => fourthRead U C₀ ν ε T ξ A

/-- The fourth harmonic normal equations for the original D, together
with membership in the fourth grade, hold before testing against the true source. -/
theorem fourth_part_spec {A : Quad} (h : ReturnInput A) :
    (∃ K : ComplexSlots J 4,X(A)=E K) ∧
    ∀ L : ComplexSlots J 4,D(A)-X(A) ∈ orthogonalTests H (E L) := by
  obtain ⟨K,k,b⟩ := (return_split p a s h.1 h.2 T ξ).2.2.2
  have e : X(A)=E K := by rw [fourthPart,k,add_sub_cancel_right]
  exact ⟨⟨K,e⟩,e.symm ▸ b⟩

theorem fourth_part_unique {A : Quad} (h : ReturnInput A) {K : ComplexSlots J 4}
    (b : ∀ L : ComplexSlots J 4,D(A)-E K ∈ orthogonalTests H (E L)) :
    X(A)=E K := by
  obtain ⟨⟨F,f⟩,u⟩ := fourth_part_spec (T:=T) (ξ:=ξ) p a s h
  rw [f] at u ⊢
  have v (L : ComplexSlots J 4) : E L ∈ orthogonalTests H (E F-E K) := by
    apply return_ortho_swap
    have q := Submodule.sub_mem _ (b L) (u L)
    rwa [sub_sub_sub_cancel_left] at q
  exact sub_eq_zero.mp (return_reference_zero p a s
    ((energy_tensor_growth _ _ _).1.continuous.sub (energy_tensor_growth _ _ _).1.continuous)
    (Submodule.sub_mem _ (v F) (v K)))

theorem fourth_read_split {A : Quad} (h : ReturnInput A) (hn : 0<n) (ht : 0≤T) :
    projectedSourceRead U C₀ ν ε T ξ A=R(A)+sourceRead ν 1 ε T ξ Y(A) := by
  obtain ⟨K,k⟩ := (fourth_part_spec (T:=T) (ξ:=ξ) p a s h).1
  have e : highReturn U C₀ A T ξ=X(A)+Y(A) := (sub_add_cancel _ _).symm
  rw [projectedSourceRead,e,fourthRead,k]
  exact (oscillatory_reads p a hn ht ξ).add
    (phase_polys_mono (show 4≤6 by decide) (wick_tensor_mem _ _ _)) (wick_tensor_mem _ _ _)

theorem fourth_read_channels {A : Quad} (h : ReturnInput A) (hn : 0<n) (ht : 0≤T) :
    R(A)=read42 U ν ε T ξ (forceDiagonal U (fourthWick U A))+read44 U ν ε T ξ A :=
  add_right_cancel ((fourth_read_split (ξ:=ξ) p a s h hn ht).symm.trans
    (projected_source_split p a s h.1 h.2 hn ht ξ))

end
end SlabHeat3D.EulerSum
