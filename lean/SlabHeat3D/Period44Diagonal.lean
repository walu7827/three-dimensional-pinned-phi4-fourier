import SlabHeat3D.Period44Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Sq" => Matrix S S ℂ

local notation "Vol" => slabVolume n M

def diagonalError44 (A : Sq) (d : ℝ) :=
  (Real.sqrt Vol)⁻¹*cLength (fun i => A i i-(d:ℂ))

theorem diagonal44_constant (d : ℝ) :
    (Real.sqrt Vol)⁻¹*cLength (fun _ : S => (d:ℂ))=|d| := by
  have c : (Fintype.card S:ℝ)=Vol := by simp [Site,slabVolume,area,pow_two]
  rw [cLength,cMass,sum_const,card_univ,nsmul_eq_mul,c,
    Real.sqrt_mul slab_volume_pos.le,Real.sqrt_sq (norm_nonneg _),
    inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos slab_volume_pos).ne',
    Complex.norm_real,Real.norm_eq_abs]

theorem diagonal44_compare (A B : Sq) (x y : ℝ) :
    diagonalError44 A y≤rowGap Vol A B+diagonalError44 B x+|x-y| := by
  have a := coeff_add (fun i => A i i-B i i) (fun i => B i i-(x:ℂ))
  have b := coeff_add (fun i => A i i-(x:ℂ)) (fun _ => ((x-y:ℝ):ℂ))
  simp only [Pi.add_def,sub_add_sub_cancel,Complex.ofReal_sub] at a b
  have h := mul_le_mul_of_nonneg_left (b.trans (add_le_add a le_rfl))
    (show 0≤(Real.sqrt Vol)⁻¹ by positivity)
  rw [mul_add,mul_add,←Complex.ofReal_sub,diagonal44_constant] at h
  exact h.trans (add_le_add (add_le_add (period44_diagonal A B) le_rfl) le_rfl)

theorem diagonal44_separate (A : Sq) (x y : ℝ) :
    |x-y|≤diagonalError44 A x+diagonalError44 A y := by
  have a := coeff_sub (fun i => A i i-(x:ℂ)) (fun i => A i i-(y:ℂ))
  simp only [Pi.sub_def,sub_sub_sub_cancel_left] at a
  have h := mul_le_mul_of_nonneg_left a (show 0≤(Real.sqrt Vol)⁻¹ by positivity)
  rw [mul_add,←Complex.ofReal_sub,diagonal44_constant,abs_sub_comm] at h
  exact h

end
end SlabHeat3D.EulerSum
