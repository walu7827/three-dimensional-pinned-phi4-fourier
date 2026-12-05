import SlabHeat3D.PacketReality
import SlabHeat3D.HarmonicSixthProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
open scoped Matrix MatrixOrder
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

def slabReflection (x : Phase n M) : Phase n M := (x.1 ∘ mirrorSite,x.2 ∘ mirrorSite)

theorem energy_root_mirror : (U).submatrix mirrorSite mirrorSite=U := by
  let K := physicalHartree n M hν hg he hs
  have e : K.submatrix mirrorSite mirrorSite=K := by
    unfold K physicalHartree
    rw [←hartree_matrix_mirror]
    exact congrArg (hartreeMatrix ν g ε) (funext (physical_hartree_mirror hν hg he hs))
  have p := (physical_energy_root_posDef (n:=n) (M:=M) hν hg he hs).posSemidef
  apply Eq.symm
  apply (CFC.sqrt_eq_iff K _ (physical_Hartree_posDef hν hg he hs).posSemidef.nonneg
    (p.submatrix mirrorSite).nonneg).mpr
  rw [Matrix.submatrix_mul_equiv,physical_energy_root_square]
  exact e

theorem energy_chart_mirror (x : Phase n M) :
    energyChart U (slabReflection x)=energyChart U x ∘ packetMirror := by
  have h := Matrix.submatrix_mulVec_equiv U (x.1 ∘ mirrorSite) mirrorSite mirrorSite
  rw [energy_root_mirror hν hg he hs,
    show (x.1 ∘ mirrorSite) ∘ mirrorSite.symm=x.1 by ext i; simp] at h
  funext a
  cases a with
  | inl i => exact congrFun h i
  | inr i => rfl

/-- R12 uses the already odd symbols of R13. The one-half belongs
to the quadratic Wick test, outside the frame Hessian. -/
def packetTest (V : Matrix (Site n M) (Site n M) ℝ) (u : N → ℂ)
    (a : PacketPoint → ℂ) (x : Phase n M) :=
  wickTwo (packetHessian u a) (energyChart V x)

theorem packet_test_mirror (u : N → ℂ) (a : PacketPoint → ℂ) (x : Phase n M) :
    packetTest U u a (slabReflection x)= -packetTest U u a x := by
  let H := packetHessian (M:=M) u a
  let z := energyChart U x
  have h (i j : J) : H (packetMirror i) (packetMirror j)= -H i j := packet_odd_mirror _ i j
  unfold packetTest wickTwo
  rw [energy_chart_mirror hν hg he hs,←mul_neg]
  congr 1
  change (∑ i,∑ j,H i j*((z (packetMirror i):ℂ)*z (packetMirror j)-if i=j then 1 else 0))=_
  rw [←packetMirror.sum_comp (fun i => ∑ j,H i j*
    ((z (packetMirror i):ℂ)*z (packetMirror j)-if i=j then 1 else 0)),←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←packetMirror.sum_comp (fun j => H (packetMirror i) j*
    ((z (packetMirror (packetMirror i)):ℂ)*z (packetMirror j)-if packetMirror i=j then 1 else 0))]
  simp only [h,packet_mirror_twice,packetMirror.injective.eq_iff,neg_mul,sum_neg_distrib]
  rfl

end
end SlabHeat3D
