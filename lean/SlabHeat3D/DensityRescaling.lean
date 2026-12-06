import SlabHeat3D.DensityIntervals
namespace SlabHeat3D
open MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

/-- The long part g_n in R21 (188). The indicator uses microscopic time. -/
def macroLong (n : ℕ) (j : ℝ → ℂ) (x : ℝ) :=
  (n:ℂ)*(Ici (densityCut n)).indicator j ((n:ℝ)*x)

variable {n : ℕ} {B : ℝ} {j : ℝ → ℂ}
local notation "u" => densityCut n
local notation "T" => B*(n:ℝ)
local notation "μ₀" => volume.restrict (Icc (0:ℝ) B)

theorem macro_long_mem (cj : Continuous j) (n : ℕ) : MemLp (macroLong n j) 2 μ₀ := by
  have c : Continuous (fun x : ℝ => (n:ℂ)*j ((n:ℝ)*x)) := by fun_prop
  have e : macroLong n j=((fun x : ℝ => (n:ℝ)*x) ⁻¹' Ici (densityCut n)).indicator
      (fun x => (n:ℂ)*j ((n:ℝ)*x)) := by
    funext x
    by_cases h : densityCut n≤(n:ℝ)*x <;> simp [macroLong,Set.indicator,h]
  rw [e]
  exact (continuous_density_mem c).indicator (measurableSet_Ici.preimage (by fun_prop))

theorem density_rescale (hb : 0≤B) (hn : 0<n) (f : ℝ → ℝ) :
    (∫ x in Icc (0:ℝ) B,f ((n:ℝ)*x))=(n:ℝ)⁻¹*∫ t in Icc (0:ℝ) T,f t := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_mul_left f (by positivity : (n:ℝ)≠0),
    mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le (by positivity : 0≤T),
    integral_Icc_eq_integral_Ioc,smul_eq_mul]

theorem macro_long_square (hb : 0≤B) (hn : 0<n) (j : ℝ → ℂ) :
    (∫ x in Icc (0:ℝ) B,‖macroLong n j x‖^2)=
      (n:ℝ)*∫ t in Icc u T,‖j t‖^2 := by
  let f := (Ici u).indicator (fun t => ‖j t‖^2)
  have e (x : ℝ) : ‖macroLong n j x‖^2=(n:ℝ)^2*f ((n:ℝ)*x) := by
    by_cases h : u≤(n:ℝ)*x <;> simp [macroLong,Set.indicator,h,f,mul_pow]
  have a : Ici u ∩ Icc 0 T=Icc u T := by
    ext t
    simp only [mem_inter_iff,mem_Ici,mem_Icc]
    have := density_cut_pos hn
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,this.le.trans h.1,h.2⟩⟩
  simp_rw [e]
  rw [integral_const_mul,density_rescale hb hn]
  unfold f
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,a]
  field_simp

theorem macro_short_error (hb : 0≤B) (hn : 0<n) (le : u≤T) (j : ℝ → ℂ) :
    (∫ x in Icc (0:ℝ) B,‖(n:ℂ)*j ((n:ℝ)*x)-macroLong n j x‖)=
      ∫ t in Icc 0 u,‖j t‖ := by
  let f := (Iio u).indicator (fun t => ‖j t‖)
  have e (x : ℝ) : ‖(n:ℂ)*j ((n:ℝ)*x)-macroLong n j x‖=(n:ℝ)*f ((n:ℝ)*x) := by
    rcases le_or_gt u ((n:ℝ)*x) with h|h
    · simp [macroLong,Set.indicator,h,not_lt.mpr h,f]
    · simp [macroLong,Set.indicator,h,not_le.mpr h,f]
  have a : Iio u ∩ Icc 0 T=Ico 0 u := by
    ext t
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    grind
  simp_rw [e]
  rw [integral_const_mul,density_rescale hb hn]
  unfold f
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,a,
    integral_Icc_eq_integral_Ico]
  field_simp

end
end SlabHeat3D
