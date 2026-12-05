import SlabHeat3D.PairMatrixBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
/-- Restrict both indices after matrix multiplication. False reads
position, true reads momentum. The resulting array has V by V entries. -/
def pairSlice (A : Mat) (s t : Bool) (ij : I × I) :=
  A (energyIndex s ij.1) (energyIndex t ij.2)

private theorem slice_sum_le (s : Bool) (f : J → ℝ) (p : ∀ a,0≤f a) :
    ∑ i,f (energyIndex s i)≤∑ a,f a := by
  rw [Fintype.sum_sum_type]
  cases s
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => p _)
  · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => p _)

theorem pair_slice_length {A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ}
    {G : ℝ} (p : 0≤G) (h : PairBound A G) (s t : Bool) :
    cLength (pairSlice A s t)≤Real.sqrt (slabVolume n M)*G := by
  have card : (Fintype.card I:ℝ)=slabVolume n M := by
    rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    rfl
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) p)
  rw [c_length_sq,mul_pow,Real.sq_sqrt slab_volume_pos.le,←card,←nsmul_eq_mul,←card_univ,←sum_const,
    cMass,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  let a := energyIndex s i
  have b := input_row_mass p h (Pi.single a 1)
  rw [←c_length_sq (Pi.single a 1),single_length,one_pow,mul_one] at b
  have r : cMass (A a)≤G^2 := by simpa [Pi.single_apply,ite_mul] using b
  exact (slice_sum_le t (fun j => ‖A a j‖^2) (fun _ => sq_nonneg _)).trans r

theorem pair_slice_difference (A B : Mat) (s t : Bool) :
    cLength (pairSlice A s t-pairSlice B s t)≤Real.sqrt (slabVolume n M)*hsDistance A B := by
  rw [hs_distance_formula,←mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos_of_pos slab_volume_pos).ne',one_mul]
  apply Real.sqrt_le_sqrt
  rw [hs_entries_mass,cMass,Fintype.sum_prod_type]
  refine le_trans ?_ (slice_sum_le s (fun a => cMass (fun b => A a b-B a b))
    (fun _ => c_mass_nonneg _))
  apply sum_le_sum
  intro i _
  exact slice_sum_le t (fun j => ‖A (energyIndex s i) j-B (energyIndex s i) j‖^2)
    (fun _ => sq_nonneg _)

end
end SlabHeat3D
