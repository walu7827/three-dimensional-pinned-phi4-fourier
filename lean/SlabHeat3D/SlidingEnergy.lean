import SlabHeat3D.SlidingError
import SlabHeat3D.FrozenSlab
import SlabHeat3D.SlabPolynomialBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
def slideVector (L : ℕ) (v : J → ℂ) (b : N) (a : J) :=
  slideWeight L b (packetSite a).1*v a

theorem slide_isometry {L : ℕ} (pos : 0<L) (h : L≤n+1) (v : J → ℂ) :
    cLength (Function.uncurry (slideVector L v))=cLength v := by
  unfold cLength cMass
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Function.uncurry,slideVector,norm_mul,mul_pow,←sum_mul,slide_partition pos h,one_mul]

private theorem read_mode_contraction (t : SlabMode) (v : J → ℂ) :
    cLength (readMode t v)≤cLength v := by
  let u : SlabMode := {t with coeff := fun _ => 1,continuous := continuous_const}
  have a := mode_action_bound u zero_le_one (fun _ _ => by simp [u]) v
  simpa only [mode_matrix_action,u,one_mul,readMode] using a

def slideRemainder (L : ℕ) (t : SlabMode) (v : J → ℂ) (z : N × J) :=
  slideError t L (packetSite z.2).1 z.1*readMode t v z.2

theorem slide_remainder_bound {L : ℕ} (pos : 0<L) (h : L≤n+1) (t : SlabMode)
    (p : ℤ) (c : ℂ) (hc : ∀ X,t.coeff X=c*fourier p (unitAngle X)) (v : J → ℂ) :
    cLength (slideRemainder L t v)≤slideCost p t.normal c L n*cLength v := by
  have cp := slide_cost_nonneg p t.normal c L n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_mode_contraction t v) cp)
  change Real.sqrt (cMass _)≤_*Real.sqrt (cMass _)
  rw [←Real.sqrt_sq cp,←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [cMass,Fintype.sum_prod_type,sum_comm,cMass,mul_sum]
  apply sum_le_sum
  intro a _
  have e := pow_le_pow_left₀ (coeff_nonneg _) (slide_error_bound pos h t p c hc (packetSite a).1) 2
  rw [c_length_sq] at e
  simp only [slideRemainder,norm_mul,mul_pow,←sum_mul]
  exact mul_le_mul_of_nonneg_right e (sq_nonneg _)

variable {ι : Type*} [Fintype ι]

theorem slide_frozen_bound {L : ℕ} (pos : 0<L) (h : L≤n+1) (P : ι → SlabMode)
    {C : ℝ} (cp : 0≤C)
    (hc : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ w : Bool → ℂ,
      cLength (fun i => ∑ j,slabSymbol P x i j*w j)≤C*cLength w) (v : J → ℂ) :
    cLength (fun z : N × J => frozenSlab P (rowPosition z.1) (slideVector L v z.1) z.2)≤
      C*cLength v := by
  rw [←slide_isometry pos h v]
  apply coeff_of_square cp
  rw [Fintype.sum_prod_type,cMass,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro b _
  have e := pow_le_pow_left₀ (coeff_nonneg _) (frozen_slab_bound P cp hc b (slideVector L v b)) 2
  rw [mul_pow,c_length_sq,c_length_sq] at e
  exact e

end
end SlabHeat3D
