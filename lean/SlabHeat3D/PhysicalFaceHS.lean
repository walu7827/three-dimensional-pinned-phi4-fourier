import SlabHeat3D.FaceFejerEnergy
import SlabHeat3D.PhysicalFacePolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- Uniform input to the sliding interval argument after (51).
This bound is on the two-by-two symbol, before slab quantization. -/
theorem face_fejer_action_bound {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ)
    (j : ℕ) (x : PacketPoint) (v : Bool → ℂ) :
    cLength (fun a => ∑ b,slabSymbol (faceFejer ν ℓ l q j) x a b*v b)≤2*cLength v := by
  have row (a : Bool) :
      ‖∑ b,slabSymbol (faceFejer ν ℓ l q j) x a b*v b‖≤‖v true‖+‖v false‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_bool]
    simp only [norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (face_fejer_bound hν ℓ l q j x a true))
      (mul_le_of_le_one_left (norm_nonneg _) (face_fejer_bound hν ℓ l q j x a false))
  apply coeff_of_square (by norm_num)
  simp only [cMass,Fintype.sum_bool]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Fintype.sum_bool] using row true) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Fintype.sum_bool] using row false) 2)).trans ?_
  nlinarith only [sq_nonneg (‖v true‖-‖v false‖)]

open PacketTopology
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
include scale

/-- R6 (51), on the original slab. The polynomials are the product
Fejér means of (45). Their uniform bound is face_fejer_bound. The
inner size limit precedes the outer polynomial limit. -/
theorem physical_face_hs_approximation (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Tendsto (fun j => limsup (fun n =>
      (Real.sqrt (slabVolume n (m n)))⁻¹*
        Real.sqrt (∑ a,∑ b,‖faceHessian (U n) (l*ε n^2/q) a b-
          slabQuantize (faceFejer ν ℓ l q j) a b‖^2)) atTop) atTop (𝓝 0) := by
  obtain ⟨g,hg,hg1⟩ := frame_envelope_exists
  exact face_hs_approximation g hg1 hm
    (Eventually.of_forall fun n => face_hessian_bound hν unitSpring (he n) (hs n) _)
    (physical_face_propagation hν he hs scale g hg hg1 l q)
    (faceFejer ν ℓ l q) (face_fejer_energy_limit hν ℓ l q)

end
end SlabHeat3D
