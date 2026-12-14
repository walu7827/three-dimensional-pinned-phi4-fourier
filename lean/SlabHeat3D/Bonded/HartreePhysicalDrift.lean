import SlabHeat3D.HartreePhysicalDrift
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem physical_harmonic_stiffness_force (ν g : ℝ) (x : Phase n M) (i : I) :
    positionD i (energy ν g 0) x=(hartreeMatrix ν g 0 (0:Field n M) *ᵥ x.1) i := by
  let H := hartreeMatrix ν g 0 (0:Field n M)
  let q := x.1
  let w : Field n M := Pi.single i 1
  have hsym (v z : Field n M) : v ⬝ᵥ (H *ᵥ z)=z ⬝ᵥ (H *ᵥ v) := by
    rw [hartree_bilinear,hartree_bilinear,dotProduct_comm (slabIncidence *ᵥ v)]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  let γ := fun t : ℝ => q+t • w
  have E (t : ℝ) : 2*potential ν g 0 (γ t)=q ⬝ᵥ (H *ᵥ q)+
      t*(2*(w ⬝ᵥ (H *ᵥ q)))+t^2*(w ⬝ᵥ (H *ᵥ w)) := by
    rw [←physical_harmonic_stiffness_energy]; change (q+t • w) ⬝ᵥ (H *ᵥ (q+t • w))=_
    rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
      dotProduct_add,dotProduct_smul,hsym q w]; simp only [smul_eq_mul]; ring
  have hd : HasDerivAt γ w 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q)
  have hv : DifferentiableAt ℝ (potential ν g 0) (γ 0) := by unfold potential; fun_prop
  have h := (hv.hasFDerivAt.comp_hasDerivAt 0 hd).const_mul 2
  have h0 := ((hasDerivAt_const (0:ℝ) (q ⬝ᵥ (H *ᵥ q))).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (2*(w ⬝ᵥ (H *ᵥ q))))).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (w ⬝ᵥ (H *ᵥ w)))
  change HasDerivAt (fun t : ℝ => 2*potential ν g 0 (γ t)) _ 0 at h
  simp_rw [E] at h
  have eq := h.unique h0
  simp [γ,w,single_dotProduct] at eq
  rw [positionD,position_energy_direction]; change fderiv ℝ (potential ν g 0) q (Pi.single i 1)=(H *ᵥ q) i
  linarith only [eq]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "v⋆" => hartreeProfile n M hν hg hε hs

end
end SlabHeat3D.Bonded
