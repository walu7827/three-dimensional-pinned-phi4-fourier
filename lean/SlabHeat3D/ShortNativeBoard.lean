import SlabHeat3D.ShortBoardRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Sq" => Matrix J J ℂ
local notation "K₀" => physicalHartree n M hν unitSpring he hs

theorem short_chart_cancel (A D : Root) (h : A*D=1) :
    complexChart A*complexChart D=1 := by
  have e (H : Root) : complexChart H=complexStiffness (shortChart H) := by
    ext a b : 1
    exact congrArg Complex.ofReal (short_chart_entry H a b).symm
  rw [e,e,←short_complex_mul,short_chart_mul,h,short_chart_one]
  ext a b : 1
  simp [complexStiffness,Matrix.one_apply]

theorem short_native_board (A : Sq) (t : ℝ) :
    fourthOutput W A t=shortBoard (complexChart W) (nativeTwoTime W K₀⁻¹) A t := by
  have inv := physical_energy_root_inverse (n:=n) (M:=M) hν unitSpring he hs
  have x (s : ℝ) : nativeTwoTime W K₀⁻¹ s*complexChart W=
      complexChart W⁻¹*evolutionMatrix W s := by
    rw [native_two_time_chart hν he hs s,Matrix.mul_assoc,Matrix.mul_assoc,
      short_chart_cancel _ _ inv.1,mul_one]
  have r (s : ℝ) (i : I) (j : J) :
      (complexChart W⁻¹*evolutionMatrix W s) (.inl i) j=
        (oneCoefficientFlow W s (energyTestRow W (siteTestRow i)) j:ℂ) := by
    rw [Matrix.mul_apply,←coefficient_entry_apply,return_site_row,Complex.ofReal_sum]
    apply sum_congr rfl
    intro a _
    rw [Complex.ofReal_mul,mul_comm]
    cases a <;> rfl
  have z (v : J → ℝ) (j : J) : oneCoefficientFlow W 0 v j=v j := by
    rw [←coefficient_entry_apply]
    simp [coefficient_entry_zero,ite_mul]
  rw [return_products_eq,shortBoard,x,x,←Matrix.mul_assoc (complexChart W),
    short_chart_cancel _ _ inv.2.1,one_mul]
  congr 1
  · exact funext fun i => funext fun j => (r t i j).symm
  · exact funext fun i => funext fun j => by rw [r,z]
  · funext i j
    rw [flowedMomentumRow,Matrix.mul_apply]
    exact sum_congr rfl fun a _ => mul_comm _ _

end
end SlabHeat3D
