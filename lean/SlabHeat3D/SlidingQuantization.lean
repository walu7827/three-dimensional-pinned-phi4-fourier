import SlabHeat3D.SlidingEnergy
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
variable {ι : Type*} [Fintype ι]

/-- Localize the output row. Subtract the constant-coefficient convolution
of the localized input. Both terms use the very same periodic shift. -/
theorem slide_decomposition (L : ℕ) (P : ι → SlabMode) (v : J → ℂ) :
    Function.uncurry (slideVector L (fun a => ∑ d,slabQuantize P a d*v d))=
    (fun z : N × J => frozenSlab P (rowPosition z.1) (slideVector L v z.1) z.2)+
      (fun z => ∑ i,slideRemainder L (P i) v z) := by
  funext z
  simp only [Function.uncurry,Pi.add_apply,slideVector,slab_quantize_action,mul_sum,
    frozenSlab,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,mode_matrix_action]
  by_cases h : packetMomentum z.2=(P i).output
  · simp only [slideRemainder,readMode,slideError,if_pos h,slideVector,
      (energy_index_read _ _).1,Prod.fst_add,modeStep]
    ring
  · simp [slideRemainder,readMode,h]

/-- Only the vanishing remainder is summed mode by mode. The leading
constant C bounds the entire matrix symbol, independently of slab sizes. -/
theorem slide_quantize_bound {L : ℕ} (pos : 0<L) (h : L≤n+1)
    (P : ι → SlabMode) (p : ι → ℤ) (c : ι → ℂ)
    (hp : ∀ i X,(P i).coeff X=c i*fourier (p i) (unitAngle X))
    {C : ℝ} (cp : 0≤C)
    (hc : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ w : Bool → ℂ,
      cLength (fun i => ∑ j,slabSymbol P x i j*w j)≤C*cLength w) (v : J → ℂ) :
    cLength (fun a => ∑ d,slabQuantize P a d*v d)≤
      (C+∑ i,slideCost (p i) (P i).normal (c i) L n)*cLength v := by
  rw [←slide_isometry pos h,slide_decomposition,add_mul,sum_mul]
  refine (coeff_add _ _).trans (add_le_add (slide_frozen_bound pos h P cp hc v) ?_)
  refine (packet_sum_bound univ (fun i => slideRemainder L (P i) v)).trans ?_
  exact sum_le_sum fun i _ => slide_remainder_bound pos h (P i) (p i) (c i) (hp i) v

end
end SlabHeat3D
