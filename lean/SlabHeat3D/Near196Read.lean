import SlabHeat3D.Near196Mass
import SlabHeat3D.Tail200Linear
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots J k
open Matrix

/-- Actual pairing of the symmetrized ordered tensor at the paper's
record length and frequency. -/
def bracket196 (B η : ℝ) (K : ComplexSlots J (k+1)) :=
  sourceRead ν 1 ε (B*n) (η/n) (physicalGrade p zero_le_one a U (symSlots K))

def readCost196 (B : ℝ) (j : ℕ) := Real.sqrt B*Real.sqrt (2*(j.factorial:ℝ))

def symMap196 : X →ₗ[ℂ] X where
  toFun := symSlots
  map_add' x y := by
    funext v
    simp only [symSlots,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,
      Pi.add_apply,sum_add_distrib,mul_add]
  map_smul' := sym_slots_smul

omit [NeZero M] in
theorem sym_mem196 (K : X) : symSlots K ∈ symmetricTensors J k := by
  intro σ v
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun q => K (slotPerm q v))

theorem linear196 (hn : 0<n) {B : ℝ} (hb : 0≤B) (η : ℝ)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((k+1:ℕ):ℝ)+1)^4)≤1/10) :
    ∃ f : ComplexSlots J (k+1) →ₗ[ℂ] ℂ,∀ K,
      bracket196 p a s B η K=f K ∧ ‖f K‖≤readCost196 B (k+1)*layerSize K := by
  have ht : 0≤B*(n:ℝ) := by positivity
  refine ⟨(grade200 p a s hn ht (η/n)).comp symMap196,fun K => ⟨rfl,?_⟩⟩
  have h := physical_read_bound p zero_le_one a hn (η/n) s ht le_rfl le_rfl sm (sym_mem196 K)
  have time : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  rw [readCost196,mul_assoc]
  exact h.trans (mul_le_mul time (mul_le_mul_of_nonneg_left (sym_layer_size K) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (layer_size_nonneg _)) (Real.sqrt_nonneg _))

end
end SlabHeat3D.EulerSum
