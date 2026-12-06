import SlabHeat3D.FourthReturnBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ

/-- The average over the actual interval [0,R] in R14 (121). -/
def timeMean (R : ℝ) (f : ℝ → ℂ) := (∫ t in (0:ℝ)..R,f t)/(R:ℂ)

def harmonicMean (W : Root) (R : ℝ) (f : Ph → ℂ) (x : Ph) :=
  timeMean R (fun t => harmonicTransition W t f x)

variable {R C : ℝ} {f g : ℝ → ℂ}

theorem timeMean_congr (hR : 0≤R) (e : ∀ t,0≤t → f t=g t) :
    timeMean R f=timeMean R g := by
  unfold timeMean
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR]
  exact fun t ht => e t ht.1

theorem timeMean_const (hR : 0<R) (z : ℂ) : timeMean R (fun _ => z)=z := by
  have p : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  rw [timeMean,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  field_simp

theorem timeMean_sum {ι : Type*} [Fintype ι] (R : ℝ) (c : ι → ℝ → ℂ)
    (h : ∀ i,Continuous (c i)) (v : ι → ℂ) :
    timeMean R (fun t => ∑ i,c i t*v i)=∑ i,timeMean R (c i)*v i := by
  unfold timeMean
  rw [intervalIntegral.integral_finset_sum (f:=fun i t => c i t*v i) (fun i _ => ((h i).mul continuous_const).intervalIntegrable _ _),
    sum_div]
  exact sum_congr rfl fun i _ => by rw [intervalIntegral.integral_mul_const]; ring

theorem timeMean_difference (hR : 0<R) (a : ContinuousOn f (Ici 0))
    (b : ContinuousOn g (Ici 0)) (h : ∀ t ∈ Icc 0 R,‖f t-g t‖≤C) :
    ‖timeMean R f-timeMean R g‖≤C := by
  have sub : Set.uIcc 0 R ⊆ Ici 0 := by
    rw [uIcc_of_le hR.le]
    exact fun _ ht => ht.1
  have t := intervalIntegral.norm_integral_le_of_norm_le
    (μ:=volume) (f:=fun u => f u-g u) (g:=fun _ => C) hR.le
    (Eventually.of_forall fun u hu => h u ⟨hu.1.le,hu.2⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at t
  rw [timeMean,timeMean,←sub_div,←intervalIntegral.integral_sub
    (a.mono sub).intervalIntegrable (b.mono sub).intervalIntegrable,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_le_iff₀ hR,mul_comm C]
  exact t

end
end SlabHeat3D.EulerSum
