import SlabHeat3D.Bulk205Algebra
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "Mat" => Matrix I I ℝ
local notation "O" => (hartreeMatrix ν 1 0 (0 : SlabHeat3D.Field n M))
local notation "H" => barePeriodic ν n M

open scoped MatrixOrder

def interval205 (ν : ℝ) := Icc (ν^2) (forwardCost ν 1 ^ 2+4)

include p in
theorem bare_spectrum205 : spectrum ℝ H ⊆ interval205 ν := by
  have z : 3*(0:ℝ)<ν^4 := by simpa using pow_pos p 4
  have eq : physicalHartree n M p zero_le_one le_rfl z=O := by
    simp [physicalHartree,hartreeMatrix]
  have sub : spectrum ℝ O ⊆ Icc (ν^2) (forwardCost ν 1 ^ 2) := eq ▸
    spectrum192 (n:=n) (M:=M) p le_rfl z
  have ho : (O).IsHermitian := eq ▸ (physical_Hartree_posDef p zero_le_one le_rfl z).isHermitian
  have h := (bare_periodic_positive (n:=n) (M:=M) p).isHermitian
  have lo := (algebraMap_le_iff_le_spectrum ho.isSelfAdjoint).mpr
    (fun x hx => (sub hx).1)
  have hi := (le_algebraMap_iff_spectrum_le ho.isSelfAdjoint).mpr
    (fun x hx => (sub hx).2)
  have herm (r : ℝ) : IsHermitian (algebraMap ℝ Mat r) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [IsHermitian]
  have diag (x : I → ℝ) (r : ℝ) :
      x ⬝ᵥ ((algebraMap ℝ Mat r) *ᵥ x)=r*∑ i,x i^2 := by
    rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,dotProduct_smul]
    simp [dotProduct,sq]
  have l : algebraMap ℝ Mat (ν^2)≤H := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg (h.sub (herm _)) ?_)
    intro x
    have v := (Matrix.le_iff.mp lo).dotProduct_mulVec_nonneg x
    rw [star_trivial,sub_mulVec,dotProduct_sub] at v ⊢
    rw [barePeriodic,torus_bilinear,one_mul]
    simp only [←sq]
    linarith only [v,sum_nonneg (s:=univ) (fun b _ => sq_nonneg (x (left b)-x (right b)))]
  have u : H≤algebraMap ℝ Mat (forwardCost ν 1 ^ 2+4) := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg ((herm _).sub h) ?_)
    intro x
    have v := (Matrix.le_iff.mp hi).dotProduct_mulVec_nonneg x
    rw [star_trivial,sub_mulVec,dotProduct_sub,diag] at v ⊢
    have face (j : Fin (n+1)) : (∑ b,x (j,b)^2)≤∑ i,x i^2 := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact single_le_sum (f:=fun k => ∑ b,x (k,b)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have e : (∑ b,(x (left b)-x (right b))^2)≤4*∑ i,x i^2 := calc
      _ ≤ ∑ b,(2*x (left b)^2+2*x (right b)^2) := sum_le_sum fun b _ => by
        nlinarith only [sq_nonneg (x (left b)+x (right b))]
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
        unfold left right
        linarith only [face 0,face (Fin.last n)]
    rw [barePeriodic,torus_bilinear]
    simp only [←sq]
    linarith only [e,v]
  exact fun x hx => ⟨(algebraMap_le_iff_le_spectrum h.isSelfAdjoint).mp l x hx,
    (le_algebraMap_iff_spectrum_le h.isSelfAdjoint).mp u x hx⟩

/-- The real spectral estimate of Read192Roots, here for both positive
stiffness matrices on a common interval. -/
theorem spectral205 {A : Mat} (ha : A.PosDef) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {δ : ℝ} (hd : 0<δ)
    (b : ∀ x ∈ spectrum ℝ A,|f x|≤δ) : ‖cfc f A‖≤δ := by
  have self := ha.isHermitian.isSelfAdjoint
  let Z := cfc f A
  have ht : Zᵀ=Z := by
    have h : IsSelfAdjoint Z := by unfold Z; cfc_tac
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq
  have h : Z*Z≤algebraMap ℝ Mat (δ^2) := by
    unfold Z
    rw [←cfc_mul f f A hf hf]
    apply (cfc_le_algebraMap_iff _ _ A (hf.mul hf) self).mpr
    intro x hx
    rw [←sq]
    exact sq_le_sq.mpr ((b x hx).trans (le_abs_self _))
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro y
  have q := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y.ofLp
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Algebra.algebraMap_eq_smul_one,
    smul_mulVec,one_mulVec,dotProduct_smul,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,ht] at q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ofLp_toEuclideanCLM]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [sq,dotProduct] at q ⊢
  exact q

end
end SlabHeat3D.EulerSum
