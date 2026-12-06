import SlabHeat3D.Low152Power
import SlabHeat3D.Force152Middle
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
open Matrix

def lowValue152 (T ξ : ℝ) (A : J → J → ℂ) :=
  -(ε:ℂ)*sourceRead ν 1 ε T ξ (forceLow152 p a s (Matrix.of A) T ξ)

theorem lowValue152_mix (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
    (A D : J → J → ℂ) (c d : ℂ) :
    lowValue152 p a s T ξ (c • A+d • D)=
      c*lowValue152 p a s T ξ A+d*lowValue152 p a s T ξ D := by
  let H := fun (X : J → J → ℂ) => forceHessian152 p a s (Matrix.of X) T ξ
  let P := fun (X : J → J → ℂ) => forceDiagonal U (testQ152 p a s (Matrix.of X) T ξ)
  have e (X i) : P X i=forcePair (H X) (Pi.single (.inr i) 1)
      (energyTestRow U (siteTestRow i)) :=
    force_diagonal_read p a s (symmetric152 p a s _) _
  have f (i) : P (c • A+d • D) i=c*P A i+d*P D i := by
    have m : H (c • A+d • D)=c • H A+d • H D :=
      forceHessian152_mix p a s T ξ (Matrix.of A) (Matrix.of D) c d
    simp only [e,m,forcePair,cPair,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have l : returnInputMatrix U (P (c • A+d • D))=
      c • returnInputMatrix U (P A)+d • returnInputMatrix U (P D) := by
    funext i j
    simp only [returnInputMatrix,returnSiteMatrix,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  let Q := fun (X : J → J → ℂ) => fourthWick U (returnInputMatrix U (P X))
  have m (X) : Q X ∈ phasePolys n M 2 := wick_tensor_mem _ _ _
  have r := oscillatory_reads (M:=M) (k:=2) p a hn ht ξ
  change -(ε:ℂ)*sourceRead ν 1 ε T ξ (fourthWick U (returnInputMatrix U (P (c • A+d • D))))=_
  rw [l,fourth_wick_add,fourth_wick_scale,fourth_wick_scale,
    r.add (Submodule.smul_mem _ c (m A)) (Submodule.smul_mem _ d (m D)),
    r.scale (m A),r.scale (m D)]
  change -(ε:ℂ)*(c*sourceRead ν 1 ε T ξ (Q A)+d*sourceRead ν 1 ε T ξ (Q D))=
    c*(-(ε:ℂ)*sourceRead ν 1 ε T ξ (Q A))+d*(-(ε:ℂ)*sourceRead ν 1 ε T ξ (Q D))
  ring

end
end SlabHeat3D.EulerSum
