import SlabHeat3D.Loss208Marginal
import SlabHeat3D.Loss208Cycle
import SlabHeat3D.BareCollisionOperator
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
variable {f : SlabWave → ℂ}

include p in
private theorem first_square (f : SlabWave → ℂ) (k : FreeWaves) :
    square208 ν f 0 k=marginal208 ν f k := by
  have a := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,k.1)).ne'
  simp [square208,bareCollisionWeight,Fin.prod_univ_four,collisionWaves,collisionSigns,
    waveSign,marginal208,div_eq_mul_inv]
  field_simp

include p in
/-- The four diagonal products in the prescribed bilinear q₃ form.
The cross products remain in the full collision operator. -/
theorem diagonal_loss208 {g : SlabWave → ℂ} (c : Continuous f) (d : Continuous g) :
    (9*(π:ℂ)/16)*(∫ k,∑ i,(bareCollisionWeight ν i k*f (collisionWaves k i))*
      (bareCollisionWeight ν i k*g (collisionWaves k i)) ∂ρ)=
      ∫ k,f k*(2*(loss208 ν k:ℂ)*g k) ∂waveLaw := by
  let h := fun k => f k*g k
  have a : Continuous h := c.mul d
  have e (k : FreeWaves) (i : Fin 4) :
      (bareCollisionWeight ν i k*f (collisionWaves k i))*(bareCollisionWeight ν i k*g (collisionWaves k i))=
        square208 ν h i k := by unfold square208 h; ring
  have q (k) : f k*(2*(loss208 ν k:ℂ)*g k)=2*(h k*(loss208 ν k:ℂ)) := by unfold h; ring
  simp_rw [e,q]
  rw [integral_finset_sum _ (fun i _ => (square_cont208 p a i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),integral_const_mul,r23_208 p a]
  rw [sum_congr rfl (fun i _ => same_square208 p a i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [first_square p]
  norm_num
  ring

end
end SlabHeat3D.EulerSum
