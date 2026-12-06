import SlabHeat3D.PeriodicHartreeGeometry
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

omit [NeZero M] in
private theorem min_edge (q : Field n M) (i a b : I) (hm : ∀ j,q i≤q j) :
    ((Pi.single i (1:ℝ) : Field n M) b-(Pi.single i (1:ℝ) : Field n M) a)*(q b-q a)≤0 := by
  classical
  by_cases hb : b=i <;> by_cases ha : a=i <;> simp [Pi.single_apply,hb,ha] <;> linarith only [hm a,hm b]

theorem open_hartree_minimum (ν g ε : ℝ) (hg : 0≤g) (v q : Field n M) (i : I) (hm : ∀ j,q i≤q j) :
    (hartreeMatrix ν g ε v *ᵥ q) i≤(ν^2+3*ε*v i)*q i := by
  have h := hartree_bilinear ν g ε v (Pi.single i 1) q
  rw [single_dotProduct,one_mul] at h
  have site : (∑ j,(ν^2+3*ε*v j)*(Pi.single i (1:ℝ) : Field n M) j*q j)=(ν^2+3*ε*v i)*q i := by
    classical
    simp [Pi.single_apply,mul_ite,ite_mul]
  rw [h,site]
  apply add_le_of_nonpos_right; apply mul_nonpos_of_nonneg_of_nonpos hg
  unfold dotProduct; apply Finset.sum_nonpos; intro e _
  rw [slab_incidence_apply,slab_incidence_apply]; exact min_edge _ _ _ _ hm

theorem torus_hartree_minimum (ν g ε : ℝ) (hg : 0≤g) (v q : Field n M) (i : I) (hm : ∀ j,q i≤q j) :
    (torusHartree ν g ε v *ᵥ q) i≤(ν^2+3*ε*v i)*q i := by
  rw [torus_hartree_stencil]; apply add_le_of_nonpos_right; apply mul_nonpos_of_nonneg_of_nonpos hg
  have h (k : I) : cycleDifference k q i≤0 := add_nonpos (sub_nonpos.mpr (hm _)) (sub_nonpos.mpr (hm _))
  exact add_nonpos (add_nonpos (h _) (h _)) (h _)

private theorem green_positive {K : Matrix I I ℝ} {d : Field n M} (hK : K.PosDef) (hd : ∀ i,0<d i)
    (hm : ∀ (q : Field n M) (i : I),(∀ j,q i≤q j) → (K *ᵥ q) i≤d i*q i) (i j : I) : 0≤K⁻¹ i j := by
  let u := K⁻¹.col j
  have h : K *ᵥ u=Pi.single j 1 := by
    dsimp [u]; rw [←mulVec_single_one,mulVec_mulVec,mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hK.isUnit),one_mulVec]
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  have hh := hm u b (fun x => hb x (Finset.mem_univ _))
  rw [h] at hh
  have pos : 0≤(Pi.single j (1:ℝ) : Field n M) b := by by_cases h : b=j <;> simp [Pi.single_apply,h]
  have non : 0≤u b := nonneg_of_mul_nonneg_right (pos.trans hh) (hd b)
  exact non.trans (hb i (Finset.mem_univ _))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε in
theorem physical_green_nonnegative {v : Field n M} (hv : ∀ i,0≤v i) (i j : I) :
    0≤(hartreeMatrix ν g ε v)⁻¹ i j :=
  green_positive (d:=fun i => ν^2+3*ε*v i) (physical_hartree_posDef hν hg hε hv) (fun i => by have := hv i; positivity)
    (open_hartree_minimum ν g ε hg v) i j

include hν hg hε in
theorem torus_green_nonnegative {v : Field n M} (hv : ∀ i,0≤v i) (i j : I) :
    0≤(torusHartree ν g ε v)⁻¹ i j :=
  green_positive (d:=fun i => ν^2+3*ε*v i) (torus_hartree_posDef hν hg hε hv) (fun i => by have := hv i; positivity)
    (torus_hartree_minimum ν g ε hg v) i j

/-- Apply the positive inverse to an actual positive supersolution. -/
theorem green_barrier_bound {K : Matrix I I ℝ} (hK : K.PosDef) (hn : ∀ i j,0≤K⁻¹ i j)
    {d : ℝ} (hd : 0<d) (w : Field n M) (hw : ∀ i,d*w i≤(K *ᵥ w) i) (i : I) :
    (K⁻¹ *ᵥ w) i≤w i/d := by
  apply (le_div_iff₀ hd).mpr
  have a := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hw j) (hn i j))
  have eq : (K⁻¹ *ᵥ (K *ᵥ w)) i=w i := by rw [mulVec_mulVec,nonsing_inv_mul K (K.isUnit_iff_isUnit_det.mp hK.isUnit),one_mulVec]
  rw [←eq]
  change (∑ j,K⁻¹ i j*w j)*d≤∑ j,K⁻¹ i j*(K *ᵥ w) j
  rw [Finset.sum_mul]
  simpa only [mul_assoc,mul_comm d] using a

end
end SlabHeat3D
