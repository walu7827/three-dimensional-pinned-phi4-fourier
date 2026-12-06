import SlabHeat3D.FaceHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
variable {f : PacketPoint → Bool → ℂ} {ι : Type*} [Fintype ι]

/-- R6 (51), conditional on (50) and the paper's matrix L² approximation.
The number of terms may grow with j. Take the size limit for each j first. -/
theorem face_hs_approximation (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (ha : ∀ᶠ n in atTop,PairBound (A n) (1/2))
    (h50 : FacePacketPropagation g A f)
    {I : ℕ → Type*} [∀ j,Fintype (I j)] (P : ∀ j,I j → SlabMode)
    (hP : Tendsto (fun j => matrixSymbolEnergy (faceSymbolDifference f (P j))) atTop (𝓝 0)) :
    Tendsto (fun j => limsup (fun n =>
      (Real.sqrt (slabVolume n (m n)))⁻¹*
        Real.sqrt (∑ a,∑ b,‖A n a b-slabQuantize (P j) a b‖^2)) atTop) atTop (𝓝 0) := by
  have t := hP.sqrt
  rw [Real.sqrt_zero] at t
  apply t.congr
  intro j
  have h := (face_polynomial_hs_limit g hg hm ha h50 (P j)).2.sqrt
  symm
  apply Tendsto.limsup_eq
  apply h.congr
  intro n
  unfold normalizedHSSq cMass
  rw [Real.sqrt_div (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    inv_mul_eq_div]

end
end SlabHeat3D
