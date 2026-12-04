import SlabHeat3D.PhysicalEnergyAscent

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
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

def energyLinearDrift (U : Matrix I I ℝ) (y : J → ℝ) : J → ℝ :=
  Sum.elim (U *ᵥ (fun i => y (.inr i))) (fun i => -(U *ᵥ (fun j => y (.inl j))) i-friction i*y (.inr i))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "v⋆" => hartreeProfile n M hν hg hε hs

/-- Original pointwise nonlinear drift after the linear coordinate change.
The residual force contains the compensating Hartree diagonal exactly once. -/
theorem physical_hartree_drift_split (x : Phase n M) :
    energyChart U (slabDrift ν g ε x)=energyLinearDrift U (energyChart U x)-
      Sum.elim (fun _ => (0:ℝ)) (fun i => ε*((x.1 i)^3-3*v⋆ i*x.1 i)) := by
  funext j; cases j with
  | inl i => simp [energyChart,energyLinearDrift,slabDrift]
  | inr i =>
    change -positionD i (energy ν g ε) x-friction i*x.2 i=
      (-(U *ᵥ (U *ᵥ x.1)) i-friction i*x.2 i)-_
    rw [physical_quartic_force_difference,physical_harmonic_stiffness_force,mulVec_mulVec,
      physical_energy_root_square]
    simp only [physicalHartree,hartreeMatrix,add_mulVec,mulVec_diagonal,Pi.add_apply,Sum.elim_inr,
      mul_zero,zero_mul,add_zero]
    ring

/-- The one-leg deterministic reference loses energy at the two physical
faces; in particular the formula preserves multiplicities on thin slabs. -/
theorem physical_hartree_drift_dissipation (y : J → ℝ) :
    y ⬝ᵥ energyLinearDrift U y=
      -((∑ a : Face M,y (.inr (left a))^2)+∑ a : Face M,y (.inr (right a))^2) := by
  let q := fun i : I => y (.inl i)
  let p := fun i : I => y (.inr i)
  have hu : Uᵀ=U := by simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_energy_root_posDef (n:=n) (M:=M) hν hg hε hs).isHermitian.eq
  have cancel : q ⬝ᵥ (U *ᵥ p)=p ⬝ᵥ (U *ᵥ q) := by
    rw [dotProduct_mulVec,←mulVec_transpose,hu,dotProduct_comm]
  rw [←sum_friction (fun i : I => y (.inr i)^2)]
  unfold dotProduct; rw [Fintype.sum_sum_type]
  change (∑ i,q i*(U *ᵥ p) i)+(∑ i,p i*(-(U *ᵥ q) i-friction i*p i))=_
  have each (i : I) : p i*(-(U *ᵥ q) i-friction i*p i)= -(p i*(U *ᵥ q) i)-(friction i*p i^2) := by ring
  simp_rw [each]; rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  change q ⬝ᵥ (U *ᵥ p)+(-(p ⬝ᵥ (U *ᵥ q))-_)=_
  rw [cancel]; dsimp [p]; ring

end
end SlabHeat3D
