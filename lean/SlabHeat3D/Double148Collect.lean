import SlabHeat3D.Double148Contract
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

local notation "Ph" => Phase n M
local notation "Six" => Fin 6 → J

def doubleMatrix148 (V : Root) (μ ρ : Measure Ph) (X : ComplexSlots J 6) : Mat :=
  Matrix.of fun b c => collect148 X (paired148 V μ ρ) 2 ![b,c]

theorem paired148_sum (V : Root) (μ ρ : Measure Ph) (u : Six) (b : Kept148) :
    (paired148 V μ ρ u (rest148 b):ℂ)=
      ∑ t : First148 b, diff148 V μ ρ (u (orderLegs148 b t 2)) (u (orderLegs148 b t 3))*
        diff148 V μ ρ (u (orderLegs148 b t 4)) (u (orderLegs148 b t 5)) := by
  rw [paired148,dif_pos (rest148_nonempty b),double148,Complex.ofReal_sum,←sum_attach]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.ofReal_mul]
  change (pair148 V μ ρ u (first148 b t).val:ℂ)*(pair148 V μ ρ u (second148 b t).val:ℂ)=_
  rw [pairSet148,pairSet148]
  rfl

theorem double148_exact (V : Root) (μ ρ : Measure Ph) (X : ComplexSlots J 6) :
    doubleMatrix148 V μ ρ X=
      ∑ b : Kept148,∑ t : First148 b,contract148 (orderLegs148 b t) (diff148 V μ ρ) X := by
  ext c d
  simp only [doubleMatrix148,Matrix.of_apply,collect148,Matrix.sum_apply,contract148]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have e : u ∘ retain148 b= ![c,d] ↔ u (retain148 b 0)=c ∧ u (retain148 b 1)=d := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨h,j⟩
      funext i
      fin_cases i
      · exact h
      · exact j
  simp only [e]
  change (if u (retain148 b 0)=c ∧ u (retain148 b 1)=d then
    (paired148 V μ ρ u (rest148 b):ℂ)*X u else 0)=∑ t : First148 b,
    if u (retain148 b 0)=c ∧ u (retain148 b 1)=d then
      diff148 V μ ρ (u (orderLegs148 b t 2)) (u (orderLegs148 b t 3))*
      diff148 V μ ρ (u (orderLegs148 b t 4)) (u (orderLegs148 b t 5))*X u else 0
  split
  · simp only [paired148_sum,sum_mul]
  · simp only [sum_const_zero]

end
end SlabHeat3D.EulerSum
