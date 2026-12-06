import SlabHeat3D.FejerWeight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

abbrev FejerIndex (n : ℕ) := FejerPair n × FejerPair n × FejerPair n × FejerPair n

variable {n : ℕ}

/-- Frequencies are differences of the two indices in each Fejér square.
Keep multiplicities in the sum, with position in the row coefficient. -/
def fejerCharacter (r : FejerIndex n) (x : PacketPoint) :=
  fourier (fejerFreq r.2.1) (unitAngle x.1)*
    (fourier (fejerFreq r.1) x.2.1*
      (fourier (fejerFreq r.2.2.1) x.2.2.1*fourier (fejerFreq r.2.2.2) x.2.2.2))

def fejerCoefficient (r : FejerIndex n) (t : FrameSpace) :=
  conj (fejerCharacter r (framePoint t))/((n:ℂ)+1)^4

theorem frame_kernel_expand (n : ℕ) (x : PacketPoint) (t : FrameSpace) :
    (frameKernel n x t:ℂ)=∑ r : FejerIndex n,fejerCharacter r x*fejerCoefficient r t := by
  simp only [frameKernel,Complex.ofReal_mul,fejer_expand,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  iterate 4 (apply sum_congr rfl; intro _ _)
  simp only [fejerCoefficient,fejerCharacter,framePoint,map_mul,div_eq_mul_inv,←inv_pow]
  ring

theorem fejer_coefficient_integrable (r : FejerIndex n) :
    Integrable (fejerCoefficient r) frameLaw := by
  have c : Continuous (fejerCoefficient r) := by
    unfold fejerCoefficient fejerCharacter framePoint
    fun_prop
  apply Integrable.of_bound c.aestronglyMeasurable (1/‖((n:ℂ)+1)^4‖)
  filter_upwards with t
  simp only [fejerCoefficient,fejerCharacter,norm_div,Complex.norm_conj,norm_mul,wave_unit,one_mul,le_refl]

def fejerMode (r : FejerIndex n) (w : ℂ) (i j : Bool) : SlabMode where
  output := i
  input := j
  normal := fejerFreq r.1
  first := fejerFreq r.2.2.1
  second := fejerFreq r.2.2.2
  coeff := fun X => w*fourier (fejerFreq r.2.1) (unitAngle X)
  continuous := by fun_prop

/-- These are the position characters needed to freeze rows across
the periodic seam in the operator norm step after (51). -/
theorem fejer_mode_position (r : FejerIndex n) (w : ℂ) (i j : Bool) :
    ∃ p : ℤ,∃ c : ℂ,∀ X,(fejerMode r w i j).coeff X=c*fourier p (unitAngle X) :=
  ⟨_,_,fun _ => rfl⟩

end
end SlabHeat3D
