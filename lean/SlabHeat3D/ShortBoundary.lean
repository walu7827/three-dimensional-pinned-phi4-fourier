import SlabHeat3D.ShortCovariance
import SlabHeat3D.ShortHSPath
import SlabHeat3D.TrajectoryGenerator
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
theorem short_friction_mass : (∑ i : I,friction i^2)≤4*area M := by
  have e := sum_friction (n:=n) (M:=M) (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,card_face] at e
  have b (i : I) : friction i^2≤2*friction i := by
    unfold friction
    split_ifs <;> norm_num
  refine (sum_le_sum (fun i _ => b i)).trans_eq ?_
  rw [←Finset.mul_sum,e,area]
  push_cast
  ring

private theorem friction_distance (H : Root) :
    hsDistance (complexStiffness (shortDrift H 0)) (complexStiffness (shortDrift H friction))≤
      2*Real.sqrt (1/((n:ℝ)+1)) := by
  have f : legLength (fun z : J × J => shortDrift H 0 z.1 z.2-shortDrift H friction z.1 z.2)=
      Real.sqrt (∑ i : I,friction i^2) := by
    rw [legLength,legMass,Fintype.sum_prod_type]
    simp [Fintype.sum_sum_type,shortDrift,Matrix.diagonal_apply,ite_pow]
  have a : 0<area M := by
    have m := Nat.pos_of_ne_zero (NeZero.ne M)
    unfold area
    positivity
  have b : 0<(n:ℝ)+1 := by positivity
  rw [real_hs_formula,f]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (short_friction_mass (n:=n) (M:=M)))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  rw [slabVolume,Real.sqrt_mul b.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    Real.sqrt_div zero_le_one,Real.sqrt_one,show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have p := Real.sqrt_pos_of_pos a
  have q := Real.sqrt_pos_of_pos b
  field_simp

theorem short_chart_distance :
    hsDistance (complexStiffness (shortChart K)) (complexStiffness (shortChart B))≤
      3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)) := by
  rw [real_hs_formula]
  simpa [legLength,legMass,Fintype.sum_prod_type,Fintype.sum_sum_type,
    shortChart,rootMass] using normalized_stiffness_bound (n:=n) (M:=M) hν he hs

theorem short_drift_distance :
    hsDistance (complexStiffness (shortDrift B 0)) (complexStiffness (shortDrift K friction))≤
      3*ε*(1/ν^2)+4*Real.sqrt (1/((n:ℝ)+1)) := by
  have e : hsDistance (complexStiffness (shortDrift B 0)) (complexStiffness (shortDrift K 0))=
      hsDistance (complexStiffness (shortChart K)) (complexStiffness (shortChart B)) := by
    have aux (X Y : Root) :
        hsDistance (complexStiffness (shortDrift Y 0)) (complexStiffness (shortDrift X 0))=
          hsDistance (complexStiffness (shortChart X)) (complexStiffness (shortChart Y)) := by
      simp only [real_hs_formula,legLength,legMass]
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=fun z : J × J =>
        (shortChart X z.1 z.2-shortChart Y z.1 z.2)^2)]
      have e (x y : ℝ) : -y- -x=x-y := by ring
      simp only [Fintype.sum_sum_type,shortDrift,shortChart,fromBlocks_apply₁₁,
        fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.neg_apply,
        sub_self,e,zero_pow (by decide : 2≠0),sum_const_zero,add_zero,zero_add]
    exact aux K B
  refine (hs_distance_triangle _ (complexStiffness (shortDrift K 0)) _).trans ?_
  rw [e]
  exact (add_le_add (short_chart_distance hν he hs) (friction_distance K)).trans_eq (by ring)

end
end SlabHeat3D
