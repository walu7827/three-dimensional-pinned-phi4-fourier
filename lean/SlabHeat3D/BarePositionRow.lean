import SlabHeat3D.BareBranchGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

theorem bare_inverse_id (hν : 0<ν) :
    U⁻¹*U=1 ∧ U*U⁻¹=1 ∧ U⁻¹ᵀ=U⁻¹ := by
  have p := bare_root_positive (n:=n) (M:=M) hν
  have u := (U).isUnit_iff_isUnit_det.mp p.isUnit
  exact ⟨nonsing_inv_mul _ u,mul_nonsing_inv _ u,by
    simpa only [conjTranspose_eq_transpose_of_trivial] using p.inv.isHermitian.eq⟩

theorem bare_position_entry (i : I) (b : J) :
    aRow i b=chartEntry U⁻¹ (.inl i) b := by
  simp [energyTestRow,siteTestRow,Pi.single_apply,ite_mul]

theorem bare_position_read (hν : 0<ν) (i : I) (x : Ph) :
    chartRead U (aRow i) x=x.1 i := by
  rw [chart_read_value,dotProduct]
  simp_rw [bare_position_entry]
  rw [chart_entry_left]
  change (U⁻¹ *ᵥ (U *ᵥ x.1)) i=_
  rw [mulVec_mulVec,(bare_inverse_id hν).1,one_mulVec]

/-- The single-site counterterm is the diagonal of the inverse bare
periodic stiffness on this board. -/
theorem bare_position_variance (hν : 0<ν) (i : I) :
    aRow i ⬝ᵥ aRow i=(barePeriodic ν n M)⁻¹ i i := by
  have s := (bare_inverse_id (n:=n) (M:=M) hν).2.2
  have e (j : I) : U⁻¹ i j=U⁻¹ j i := congrFun (congrFun s j) i
  rw [←bare_root_square hν,Matrix.mul_inv_rev,Matrix.mul_apply,dotProduct,Fintype.sum_sum_type]
  simp only [bare_position_entry,chartEntry,mul_zero,sum_const_zero,add_zero]
  exact sum_congr rfl fun j _ => congrArg (U⁻¹ i j * ·) (e j)

theorem bare_inverse_character (hν : 0<ν) (k : SlabGrid n M) :
    complexStiffness U⁻¹ *ᵥ slabChar k=
      ((bareFrequency ν (gridPoint 0 k):ℂ)⁻¹) • slabChar k := by
  have p : (bareFrequency ν (gridPoint 0 k):ℂ)≠0 := by
    exact_mod_cast (bare_frequency_pos hν (gridPoint 0 k)).ne'
  have v : complexStiffness U⁻¹*complexStiffness U=1 := by
    unfold complexStiffness
    rw [←Matrix.map_mul,(bare_inverse_id hν).1]
    simp
  have e := congrArg (fun z => complexStiffness U⁻¹ *ᵥ z) (bare_root_character hν k)
  dsimp only at e
  rw [mulVec_mulVec,v,one_mulVec,mulVec_smul] at e
  conv_rhs => rw [e,inv_smul_smul₀ p]

end
end SlabHeat3D
