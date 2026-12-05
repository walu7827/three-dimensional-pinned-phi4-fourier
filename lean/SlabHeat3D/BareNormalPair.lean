import SlabHeat3D.BarePolarRead
import SlabHeat3D.CenteredRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ
local notation "Z" => EuclideanSpace ℝ J
local notation "γ" => energyNormal J

def normalEntry (i j : J) (z : Z) := z i*z j-if i=j then (1:ℝ) else 0

/-- Work in the standard energy Gaussian. The chart is used only to
reuse the two cross contractions, and disappears by its exact law. -/
theorem normal_entry_pair (i j k l : J) :
    Integrable (fun z => normalEntry i j z*normalEntry k l z) γ ∧
    (∫ z,normalEntry i j z*normalEntry k l z ∂γ)=
      ((Pi.single j 1 : J → ℝ) k*(Pi.single i 1 : J → ℝ) l+(Pi.single j 1 : J → ℝ) l*(Pi.single i 1 : J → ℝ) k) := by
  have h : (3:ℝ)*0<1^4 := by norm_num
  let U := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) h
  have law := chart_normal_map (n:=n) (M:=M) zero_lt_one zero_le_one (le_refl (0:ℝ)) h
  have c : Continuous (fun z => normalEntry i j z*normalEntry k l z) := by
    unfold normalEntry
    fun_prop
  have a (v w : J) := (entry_step (n:=n) (M:=M) zero_lt_one (le_refl (0:ℝ)) h 0 v w).growth
  have b := harmonic_integrable zero_lt_one zero_le_one (le_refl (0:ℝ)) h ((a i j).mul (a k l))
  have p := (law.integrable_comp c.aestronglyMeasurable).mp b
  refine ⟨p,(sample_integral law p).2.symm.trans ?_⟩
  change (∫ x,centeredEntry U i j x*centeredEntry U k l x ∂referenceGibbs U)=_
  have e := centered_entry_pair (n:=n) (M:=M) zero_lt_one (le_refl (0:ℝ)) h
    (Pi.single i 1) (Pi.single j 1) k l
  simpa only [chart_read_value,single_dotProduct,one_mul,Pi.single_apply,centeredEntry,U] using e

theorem normal_wick_expand (A : Sq) (z : Z) :
    wickTwo A (fun i => z i)=(1/2:ℂ)*∑ i,∑ j,A i j*(normalEntry i j z:ℂ) := by
  simp [wickTwo,normalEntry,apply_ite Complex.ofReal]

theorem normal_wick_entry (A : Sq) (i j : J) :
    Integrable (fun z => (normalEntry i j z:ℂ)*wickTwo A (fun b => z b)) γ ∧
    (∫ z,(normalEntry i j z:ℂ)*wickTwo A (fun b => z b) ∂γ)=
      (1/2:ℂ)*(A j i+A i j) := by
  let F := fun k l z => A k l*((normalEntry i j z*normalEntry k l z:ℝ):ℂ)
  have p (k l) : Integrable (F k l) γ := (normal_entry_pair i j k l).1.ofReal.const_mul _
  have e (z : Z) : (normalEntry i j z:ℂ)*wickTwo A (fun b => z b)=
      (1/2:ℂ)*∑ k,∑ l,F k l z := by
    rw [normal_wick_expand,mul_left_comm]
    congr 1
    simp only [mul_sum,F,Complex.ofReal_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [e]
  have q (k) := integrable_finset_sum univ (fun l _ => p k l)
  refine ⟨(integrable_finset_sum univ (fun k _ => q k)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun k _ => q k)]
  simp_rw [integral_finset_sum _ (fun l _ => p _ l)]
  simp only [F,integral_const_mul,integral_complex_ofReal,(normal_entry_pair _ _ _ _).2]
  simp [Pi.single_apply,mul_ite,apply_ite Complex.ofReal,mul_add,sum_add_distrib]

end
end SlabHeat3D
