import SlabHeat3D.Cross148Gap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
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
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

open Matrix

def crossed148 (V : Root) (D A : Mat) (t : ℝ) (w : Fin 4) (i l : S) :=
  cPair D (posQuartic148 V l) (fourLabelRows V A t i w)

/-- Pull the additional edge back to physical coordinates before
applying the absolute row sum. -/
theorem crossed148_native (A : Mat) (t : ℝ) (w : Fin 4) (i l : S) :
    crossed148 U (diff148 U G H) A t w i l=
      ∑ b,delta44 U ν ε (.inl l) b*native44 U A t w i b := by
  have tg (i j : J) := (energyLeg (1 : Root) i).hasTemperateGrowth.mul
    (energyLeg (1 : Root) j).hasTemperateGrowth
  have e : (diff148 U G H : J → J → ℂ)=
      fun b c => cPair (delta44 U ν ε) (complexChart U b) (complexChart U c) := by
    funext b d
    rw [diff148,Matrix.of_apply,
      momentChart148 U G (fun i j => (physical_temperate_integrable p zero_le_one a (tg i j)).1),
      momentChart148 U H (fun i j => harmonic_integrable p zero_le_one a s (tg i j))]
    simp only [cPair,delta44,complexChart,←sum_sub_distrib,Complex.ofReal_sum,
      Complex.ofReal_sub,Complex.ofReal_mul,mul_sub,sub_mul]
  unfold crossed148
  rw [e]
  refine (pair_expand (delta44 U ν ε) (posQuartic148 U l) (fourLabelRows U A t i w)
    (complexChart U) (complexChart U)).symm.trans ?_
  change cPair _ (posQuartic148 U l ᵥ* complexChart U) (native44 U A t w i)=_
  unfold posQuartic148
  rw [nativeFour148_position p a s]
  simp [cPair,ite_mul]

theorem link148_native (V : Root) (A : Mat) (t : ℝ) (v : Fin 4) (i l : S) :
    link148 V A t v i l=native44 V A t v i (.inr l) := by
  simp [link148,native44,vecMul,dotProduct,Fintype.sum_sum_type,complexChart,chartEntry,apply_ite]

theorem crossed148_decay (A : Mat) {t C : ℝ} (ht : 0≤t) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (w : Fin 4) (hw : w≠3) (i l : S) :
    ‖crossed148 U (diff148 U G H) A t w i l‖≤
      crossGap148 ν*ε^2*(decayCost148 ν C*markDecay t) := by
  have z := (norm_nonneg _).trans (decayFour148 p a s A ht c decay w hw i (.inl l))
  rw [crossed148_native]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (cross148_row p a s l) z))
  rw [sum_mul]
  exact sum_le_sum fun b _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (decayFour148 p a s A ht c decay w hw i b) (norm_nonneg _)

end
end SlabHeat3D.EulerSum
