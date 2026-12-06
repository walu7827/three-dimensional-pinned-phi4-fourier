import SlabHeat3D.EnergyChartMatrix
import SlabHeat3D.SlabGridEnergy
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℝ
/-- Squared Hilbert–Schmidt norm before division by the number of sites. -/
def rootMass (B : A) := ∑ i,∑ j,(B i j)^2

omit [DecidableEq ι] in
theorem root_mass_trace (B : Matrix ι ι ℝ) :
    rootMass B=trace (B*Bᵀ) := by
  simp only [rootMass,trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

private theorem real_unitary (P : unitary A) : (P:A)*(P:A)ᵀ=1 := by
  have h : (P:A)*star (P:A)=1 := P.property.2
  simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h

/-- Left and right spectral coordinates can be different. -/
theorem root_mass_mixed (P Q : unitary A) (B : A) :
    rootMass ((P:A)ᵀ*B*(Q:A))=rootMass B := by
  rw [root_mass_trace,root_mass_trace,transpose_mul,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,←Matrix.mul_assoc (Q:A),real_unitary,Matrix.one_mul,
    ←Matrix.mul_assoc,trace_mul_cycle,←Matrix.mul_assoc,real_unitary,Matrix.one_mul]

variable {U V : Matrix ι ι ℝ}

private theorem root_diagonal (h : U.IsHermitian) :
    U=(h.eigenvectorUnitary:A)*Matrix.diagonal h.eigenvalues*(h.eigenvectorUnitary:A)ᵀ := by
  have a := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at a
  exact a

/-- In mixed coordinates the denominator in the square-root divided
difference is the sum of the two positive frequencies. -/
theorem root_mixed_entry (u : U.IsHermitian) (v : V.IsHermitian) (i j : ι) :
    let P : A := u.eigenvectorUnitary
    let Q : A := v.eigenvectorUnitary
    (Pᵀ*(U*U-V*V)*Q) i j=(u.eigenvalues i+v.eigenvalues j)*(Pᵀ*(U-V)*Q) i j := by
  let P : A := u.eigenvectorUnitary
  let Q : A := v.eigenvectorUnitary
  have up : Pᵀ*U=Matrix.diagonal u.eigenvalues*Pᵀ := by
    have t : Pᵀ*P=1 := by
      simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self u.eigenvectorUnitary
    calc
      _ = Pᵀ*(P*Matrix.diagonal u.eigenvalues*Pᵀ) := congrArg (Pᵀ*·) (root_diagonal u)
      _ = _ := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,t,Matrix.one_mul]
  have vq : V*Q=Q*Matrix.diagonal v.eigenvalues := by
    have t : Qᵀ*Q=1 := by
      simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self v.eigenvectorUnitary
    calc
      _ = Q*Matrix.diagonal v.eigenvalues*Qᵀ*Q := congrArg (·*Q) (root_diagonal v)
      _ = _ := by rw [Matrix.mul_assoc,t,Matrix.mul_one]
  change (Pᵀ*(U*U-V*V)*Q) i j=(u.eigenvalues i+v.eigenvalues j)*(Pᵀ*(U-V)*Q) i j
  rw [show U*U-V*V=U*(U-V)+(U-V)*V by noncomm_ring,mul_add,add_mul,
    ←Matrix.mul_assoc Pᵀ U,up,Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.mul_assoc (Matrix.diagonal _),←Matrix.mul_assoc Pᵀ (U-V),
    Matrix.mul_assoc _ V Q,vq,←Matrix.mul_assoc _ Q,Matrix.add_apply,diagonal_mul,mul_diagonal]
  ring

end
end SlabHeat3D
