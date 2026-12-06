import SlabHeat3D.Cut148Order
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "R" => fourLabelRows U

open Matrix

def pull148 (V : Root) (X : Mat) :=
  (complexChart V⁻¹)ᵀ*X*complexChart V⁻¹

theorem pull148_pair (V : Root) (X : Mat) (c d : J) :
    pull148 V X c d=cPair X (fun b => complexChart V⁻¹ b c) (fun b => complexChart V⁻¹ b d) := by
  simp only [pull148,Matrix.mul_apply,transpose_apply,sum_mul,cPair]
  rw [sum_comm]

theorem pull148_point (A : Mat) (v w y z : Fin 4) (ξ t : ℝ) (c d : J) :
    pull148 U (point152 U A y z (fun t i => ordered150 U G A t i v w) ξ t) c d=
      portPhase ξ t*energyPoint148 U G A t v w y z c d := by
  have h (i : S) (j : Fin 4) :
      native44 U A t j i ᵥ* complexChart U⁻¹=R A t i j := by
    rw [native44,vecMul_vecMul,short_chart_cancel _ _
      (physical_energy_root_inverse p zero_le_one a s).2.1,vecMul_one]
  rw [pull148_pair]
  simp only [cPair,point152,energyPoint148,of_apply,←h,vecMul,dotProduct,mul_sum,sum_mul]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem ordered148_cont (V : Root) (μ : Measure Ph) (A : Mat) (v w : Fin 4) (i : S) :
    Continuous (fun t => ordered150 V μ A t i v w) := by
  have h := row148_cont V A
  unfold ordered150
  fun_prop

theorem pull148_term (A : Mat) (L T ξ : ℝ) (v w y z : Fin 4) (c d : J) :
    pull148 U (term152 U G A L T ξ v w y z) c d=
      ∫ t in Icc L T,portPhase ξ t*energyPoint148 U G A t v w y z c d := by
  let f := fun t i => ordered150 U G A t i v w
  let X := point152 U A y z f ξ
  have h (b e) : IntegrableOn (fun t => X t b e) (Icc L T) :=
    (point152_cont U A y z f (ordered148_cont U G A v w) ξ b e).integrableOn_Icc
  rw [pull148_pair]
  change cPair (fun b e => ∫ t in Icc L T,X t b e) _ _=_
  rw [input_pair_integral (K:=fun t => fun b e => X t b e) h]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact (pull148_pair U (X t) c d).symm.trans (pull148_point p a s A v w y z ξ t c d)

end
end SlabHeat3D.EulerSum
