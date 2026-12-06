import SlabHeat3D.Transfer44Point
import SlabHeat3D.Transfer44Bound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

def positionLong44 (D : Root) (ν ε : ℝ) (A : Mat) (L T ξ : ℝ) :=
  size44 (sameTrace44 (delta44 D ν ε) false (long44 D A L T ξ))

theorem transfer44_cont (A : Mat) (D : J → J → ℂ) (i j : J) :
    Continuous (fun t => positionTrace44 U D A t i j) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (slots44_cont p a s A 1 _)

theorem scaledRead44_cont (A : Mat) : Continuous (scaledRead44 U ν ε A) :=
  continuous_const.mul (reading_length_cont (fun i => transfer44_cont p a s A _ i.1 i.2))

theorem transfer44_rescale (hp : 0<ε) (A : Mat) (t : ℝ) :
    size44 (positionTrace44 U (delta44 U ν ε) A t)=ε^2*scaledRead44 U ν ε A t := by
  let D := fun i j => delta44 U ν ε i j/(ε:ℂ)^2
  have e (i j : J) : positionTrace44 U (delta44 U ν ε) A t i j=
      (ε:ℂ)^2*positionTrace44 U D A t i j := by
    have w : (ε:ℂ)^2≠0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
    simp only [positionTrace44,sameTrace44,D,mul_sum,←mul_assoc,mul_div_cancel₀ _ w]
  unfold scaledRead44 size44 rowHS
  simp_rw [e,length_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [mul_left_comm]

end
end SlabHeat3D.EulerSum
