import SlabHeat3D.Tower214Micro
import SlabHeat3D.HartreeLayers
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped MatrixOrder
variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ

private theorem root_translate214 (k : Face M) (i j : I) :
    W (transverseTranslate k i) (transverseTranslate k j)=W i j := by
  let e := transverseTranslate (n:=n) k
  have h : W=(W).submatrix e e := by
    apply CFC.sqrt_unique _ (((physical_energy_root_posDef p zero_le_one a s).posSemidef.submatrix e).nonneg)
    rw [Matrix.submatrix_mul_equiv,physical_energy_root_square]
    unfold physicalHartree
    rw [←hartree_matrix_translate]
    exact congrArg (hartreeMatrix ν 1 ε) (funext (physical_hartree_transverse_translation p zero_le_one a s k))
  exact congrArg (fun L => L i j) h.symm

private def slide214 (k : Face M) : J ≃ J :=
  (transverseTranslate k).sumCongr (transverseTranslate k)

private theorem invariant214 (k : Face M) (i j : J) :
    C (slide214 k i) (slide214 k j)=C i j := by
  have d (u v : I) : (diagonal (fun i => -friction i)) (transverseTranslate k u) (transverseTranslate k v)=
      (diagonal (fun i => -friction i)) u v := by
    simp only [diagonal_apply,Equiv.apply_eq_iff_eq]
    rfl
  cases i <;> cases j <;>
    simp [energyDriftMatrix,slide214,root_translate214 p a s,d]

private def perm214 (e : J ≃ J) : G := Matrix.of fun i j => if e i=j then 1 else 0

private theorem perm_comm214 (L : G) (e : J ≃ J) (h : ∀ i j,L (e i) (e j)=L i j) :
    Commute L (perm214 e) := by
  change L * perm214 e=perm214 e * L
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [perm214,of_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [e.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simpa only [Equiv.apply_symm_apply] using (h i (e.symm j)).symm

omit [NeZero M] in
private theorem move_slide214 (k : Face M) (i : J) :
    move211 (0,k) i=slide214 k i := by
  rcases i with ⟨u,v⟩|⟨u,v⟩ <;> simp [move211,energyIndex,packetSite,packetMomentum,slide214,transverseTranslate,
    Prod.mk_add_mk]

theorem shift_comm214 (b : Bool) : Commute C (shift211 b) := by
  let k := (transverse211 (n:=n) (M:=M) b).2
  have e : transverse211 (n:=n) (M:=M) b=(0,k) := by cases b <;> rfl
  have q : (shift211 b:G)=(2:ℝ)⁻¹ • (perm214 (slide214 k)+perm214 (slide214 (-k))) := by
    ext i j
    simp [shift211,e,move_slide214,perm214,div_eq_mul_inv,mul_comm]
  rw [q]
  exact ((perm_comm214 C _ (invariant214 p a s k)).add_right
    (perm_comm214 C _ (invariant214 p a s (-k)))).smul_right _

end
end SlabHeat3D.EulerSum
