import SlabHeat3D.FourthPart
import SlabHeat3D.TotalInput
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

local notation "C₀" => hartreeProfile n M p zero_le_one a s
local notation "Quad" => J → J → ℂ
local notation "E" => energyAppellTensor U H (k:=4)
variable {T ξ : ℝ}
local notation "D(" A ")" => duhamelForce U C₀ T ξ (fourthWick U A)
local notation "Y(" A ")" => energyAppellTensor U H (returnSixSlots U A T ξ)
local notation "X(" A ")" => fourthPart U C₀ A T ξ
local notation "R(" A ")" => fourthRead U C₀ ν ε T ξ A

theorem fourth_read_add {A F : Quad} (h : ReturnInput A) (u : ReturnInput F)
    (hn : 0<n) (ht : 0≤T) : R(A+F)=R(A)+R(F) := by
  obtain ⟨⟨K,k⟩,b⟩ := fourth_part_spec (T:=T) (ξ:=ξ) p a s h
  obtain ⟨⟨L,l⟩,d⟩ := fourth_part_spec (T:=T) (ξ:=ξ) p a s u
  have v : E (K+L)=E K+E L := by
    funext x
    simp only [energyAppellTensor,Pi.add_apply,mul_add,sum_add_distrib]
  have e : X(A+F)=E (K+L) := by
    apply fourth_part_unique p a s (h.add u)
    intro Z
    rw [combined_force_add,v,←k,←l,add_sub_add_comm]
    exact Submodule.add_mem _ (b Z) (d Z)
  rw [fourthRead,e,v,fourthRead,k,fourthRead,l]
  exact (oscillatory_reads p a hn ht ξ).add (wick_tensor_mem _ _ _) (wick_tensor_mem _ _ _)

theorem fourth_read_scale {A : Quad} (h : ReturnInput A) (z : ℂ) :
    R(z • A)=z*R(A) := by
  obtain ⟨⟨K,k⟩,b⟩ := fourth_part_spec (T:=T) (ξ:=ξ) p a s h
  have v : E (z • K)=z • E K := by
    funext x
    simp only [energyAppellTensor,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have e : X(z • A)=E (z • K) := by
    apply fourth_part_unique p a s (h.scale z)
    intro Z
    rw [combined_force_scale,v,←k,←smul_sub]
    exact Submodule.smul_mem _ z (b Z)
  rw [fourthRead,e,v,fourthRead,k,source_read_smul]

theorem fourth_read_zero : R(0)=0 := by
  simpa only [zero_smul,zero_mul] using
    fourth_read_scale (T:=T) (ξ:=ξ) p a s (ReturnInput.zero (n:=n) (M:=M)) 0

end
end SlabHeat3D.EulerSum
