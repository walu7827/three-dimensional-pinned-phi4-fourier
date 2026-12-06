import SlabHeat3D.ShortPropagator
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
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
def shortEnergy (H : Root) (x : J → ℝ) :=
  let q := fun i => x (.inl i)
  let p := fun i => x (.inr i)
  q ⬝ᵥ (H *ᵥ q)+p ⬝ᵥ p

theorem short_energy_decreases (H : Root) (h : H.PosDef) (g : I → ℝ)
    (hg : ∀ i,0≤g i) (x : J → ℝ) {u : ℝ} (hu : 0≤u) :
    shortEnergy H (shortProp (shortDrift H g) u *ᵥ x)≤shortEnergy H x := by
  let y := fun t => shortProp (shortDrift H g) t *ᵥ x
  let q := fun t i => y t (.inl i)
  let p := fun t i => y t (.inr i)
  let E := fun t => shortEnergy H (y t)
  have ht : Hᵀ=H := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have d (s : ℝ) : HasDerivAt E (-(2*∑ i,g i*p s i^2)) s := by
    have a := hasDerivAt_pi.mp (short_prop_deriv (shortDrift H g) x s)
    have b : HasDerivAt q (p s) s := hasDerivAt_pi.mpr fun i =>
      (a (.inl i)).congr_deriv (short_drift_q H g (y s) i)
    let v := fun i => -(H *ᵥ q s) i-g i*p s i
    have c : HasDerivAt p v s := hasDerivAt_pi.mpr fun i =>
      (a (.inr i)).congr_deriv (short_drift_p H g (y s) i)
    have sym : q s ⬝ᵥ (H *ᵥ p s)=p s ⬝ᵥ (H *ᵥ q s) := by
      rw [dotProduct_mulVec,←ht,vecMul_transpose,ht,dotProduct_comm]
    apply ((field_dot_derivative b (field_matrix_derivative H b)).add
      (field_dot_derivative c c)).congr_deriv
    rw [sym,dotProduct_comm v (p s)]
    simp only [dotProduct,v,Finset.mul_sum,←sum_add_distrib,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have anti := antitone_of_deriv_nonpos (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv.le.trans (neg_nonpos.mpr (mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => mul_nonneg (hg i) (sq_nonneg _)))))
  simpa only [E,y,short_prop_zero,one_mulVec] using anti hu

end
end SlabHeat3D
