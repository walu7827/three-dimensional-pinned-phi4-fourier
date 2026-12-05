import SlabHeat3D.PolynomialBlocks
import SlabHeat3D.LocalContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

def spatialSymbol (P : SpatialPolynomial) (x : PacketPoint) : Matrix Bool Bool ℂ :=
  slabSymbol P.terms x

def finiteRecordSymbol (D : SpatialPolynomial) (ν ℓ l q : ℝ) (j : ℕ) (x : PacketPoint) :=
  spatialSymbol D x*(show Matrix Bool Bool ℂ from slabSymbol (faceFejer ν ℓ l q j) x)*
    spatialSymbol D x

/-- R6 (52), fixed polynomials. Both long legs are present in the
same local contraction and X is integrated once. -/
theorem fixed_shift_limit (hm : Tendsto m atTop atTop)
    (C D : SpatialPolynomial) (ν ℓ l q : ℝ) (j : ℕ) :
    Tendsto (fun n => signedContraction C.matrix
      (spatialRecord (n:=n) (M:=m n) D (slabQuantize (faceFejer ν ℓ l q j)))) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localContraction (spatialSymbol C)
        (finiteRecordSymbol D ν ℓ l q j) X)) :=
  frozen_contraction_limit hm (spatial_blocks C)
    (blocks_mul (blocks_mul (spatial_blocks D) (face_blocks ν ℓ l q j)) (spatial_blocks D))

local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- Substitute the fixed-polynomial Riemann limit into the original
integrand in (42). Removing the approximations on the limit side remains. -/
theorem local_polynomial_reduction {ν u η : ℝ} (p : 0<ν) (hu : 0≤u) (e : 0<η) :
    ∃ C D : SpatialPolynomial,
      (∀ x i j,‖lineSymbol ν u x i j-spatialSymbol C x i j‖≤η) ∧
      (∀ x i j,‖bareSymbol ν x i j-spatialSymbol D x i j‖≤η) ∧
      ∀ {ℓ : ℝ} (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (h : ∀ n,0≤ε n),
        Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
        Tendsto m atTop atTop → ∀ l q : ℝ,
        ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
          let U := hartreeEnergyRoot n (m n) p oneSpring (h n) hs
          ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/q))-
            (∫ X in (0:ℝ)..1,localContraction (spatialSymbol C)
              (finiteRecordSymbol D ν ℓ l q j) X)‖≤η := by
  obtain ⟨C,D,c,d,h⟩ := finite_shift_reduction p hu (half_pos e)
  refine ⟨C,D,fun x i j => (c x i j).trans (half_le_self e.le),
    fun x i j => (d x i j).trans (half_le_self e.le),?_⟩
  intro ℓ ε m inst he scale hm l q
  filter_upwards [h ε m he scale hm l q] with j hj
  filter_upwards [hj,Metric.tendsto_nhds.mp (fixed_shift_limit hm C D ν ℓ l q j)
    (η/2) (half_pos e)] with n hn k
  obtain ⟨hs,r⟩ := hn
  refine ⟨hs,?_⟩
  rw [dist_eq_norm] at k
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add r k.le).trans_eq (add_halves η))

end
end SlabHeat3D
