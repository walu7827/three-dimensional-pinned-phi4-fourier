import SlabHeat3D.Static44Expansion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "C" => hartreeProfile n M p zero_le_one a s
open Matrix

def gap149 (W : Root) (ν ε : ℝ) : Root := of fun i j =>
  siteMoment (gibbs n M ν 1 ε) false false i j-siteMoment (referenceGibbs W) false false i j

def sym149 (L X : Root) (e : ℝ) :=
  (-e⁻¹) • (L*X*L)-(3:ℝ) • diagonal (diag X)

def rem149 (X : Root) := (-3:ℝ) • (diagonal (diag X)*X)

local notation "Δ" => gap149 U ν ε
local notation "D" => diagonal (diag Δ)
local notation "B" => sym149 K Δ ε
local notation "R" => rem149 Δ

theorem green149 (i j : S) : siteMoment H false false i j=K⁻¹ i j := by
  have e := chart_read_pair p a s (energyTestRow U (siteTestRow i)) (energyTestRow U (siteTestRow j))
  simp_rw [site_read p a s,site_record_initial p a s] at e
  simpa [siteTestRow,Pi.single_apply,mul_ite,siteMoment,siteField,energyChart] using e

theorem gap149_symm : Δᵀ=Δ := by
  ext i j : 1
  simp only [transpose_apply,gap149,of_apply,siteMoment,mul_comm (siteField false j _)]

theorem sym149_transpose : Bᵀ=B := by
  have k : Kᵀ=K := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.eq
  simp only [sym149,transpose_sub,transpose_smul,transpose_mul,diagonal_transpose,k,
    gap149_symm p a s,Matrix.mul_assoc]

theorem ward149 (hp : 0<ε) :
    of (forceMoment44 C ν ε)=(-ε⁻¹) • (K*Δ) := by
  have h : Δ=(-ε) • (K⁻¹*of (forceMoment44 C ν ε)) := by
    ext i j : 1
    exact Complex.ofReal_injective (static44_blocks p a s i j).1
  have k := mul_nonsing_inv K (isUnit_iff_ne_zero.mpr
    (physical_Hartree_posDef p zero_le_one a s).det_pos.ne')
  rw [h,Matrix.mul_smul,←Matrix.mul_assoc,k,Matrix.one_mul,smul_smul,
    neg_mul_neg,inv_mul_cancel₀ hp.ne',one_smul]

/-- Both lines of (149) have the same diagonal correction before
the product with the full position covariance is split. -/
theorem split149 :
    (-ε⁻¹) • (K*Δ)-(3:ℝ) • (D*(K⁻¹+Δ))=B*K⁻¹+R := by
  have k := mul_nonsing_inv K (isUnit_iff_ne_zero.mpr
    (physical_Hartree_posDef p zero_le_one a s).det_pos.ne')
  rw [sym149,rem149,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc (K*Δ),k,Matrix.mul_one,Matrix.mul_add,smul_add,neg_smul (3:ℝ)]
  abel

end
end SlabHeat3D.EulerSum
