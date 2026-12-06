import SlabHeat3D.Bulk205Algebra
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "O" => (hartreeMatrix ν 1 0 (0 : SlabHeat3D.Field n M))

def depth205 (i : I) := endDepth i.1
def phaseDepth205 (i : J) := depth205 (site192 i)

omit [NeZero M] in
private theorem closing205 (i : I) (h : 0<depth205 i) (b : Face M) :
    closingIncidence b i=0 := by
  have l : i≠left b := by rintro rfl; simp [depth205,endDepth,left] at h
  have r : i≠right b := by rintro rfl; simp [depth205,endDepth,right] at h
  simp [closingIncidence,l,r]

theorem bare_match205 (ν : ℝ) :
    Match205 depth205 depth205 1 (hartreeMatrix ν 1 0 (0 : SlabHeat3D.Field n M))
      (barePeriodic ν n M) := by
  have e (i j : I) (h : 0<depth205 i ∨ 0<depth205 j) :
      (barePeriodic ν n M) i j=hartreeMatrix ν 1 0 (0 : SlabHeat3D.Field n M) i j := by
    rw [barePeriodic,torusHartree,one_smul,Matrix.add_apply,Matrix.mul_apply,add_eq_left]
    refine sum_eq_zero fun b _ => ?_
    rcases h with u|u
    · rw [transpose_apply,closing205 i u,zero_mul]
    · rw [closing205 j u,mul_zero]
  constructor
  · intro i j q
    rw [e i j (by omega)]
    have far : 1<slabSteps i j := by
      unfold depth205 endDepth at q
      unfold slabSteps
      omega
    exact ⟨stiffness_bond_support i j far,stiffness_bond_support i j far⟩
  · exact fun i j q => (e i j (by omega)).symm

theorem shift205 : ‖K-O‖≤3*ε*(1/ν^2) := by
  let v := hartreeProfile n M p zero_le_one a s
  have e : K-O=Matrix.diagonal (fun i => 3*ε*v i) := by
    ext i j
    simp [physicalHartree,hartreeMatrix,Matrix.diagonal_apply,v]
    split <;> simp
  rw [e,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have b : 0<v i ∧ v i≤1/ν^2 :=
    (physical_hartree_self_consistent p zero_le_one a s).1 i
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) b.1.le)]
  exact mul_le_mul_of_nonneg_left b.2 (by positivity)

end
end SlabHeat3D.EulerSum
