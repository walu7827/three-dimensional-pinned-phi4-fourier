import SlabHeat3D.DensityWindows
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {T u : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

/-- Use the conjugate of the already integrated density. Its norm is
known to be finite at fixed size from (181). The dual estimate makes
the bound uniform on the long interval. -/
theorem long_density_dual {n : ℕ} (hn : 0<n) (le : densityCut n≤T)
    {j : ℝ → ℂ} (cj : Continuous j) {C : ℝ} (cp : 0≤C)
    (bound : ∀ w : ℝ → ℂ,MemLp w 2 μ₀ →
      ‖∫ t,w t*j t ∂μ₀‖≤C*(timeSize T w/Real.sqrt n+markIntegral T w)) :
    (∫ t in Icc (densityCut n) T,‖j t‖^2)≤(2*C)^2/n := by
  let s := Icc (densityCut n) T
  let v := fun t => conj (j t)
  let w := s.indicator v
  let D := Real.sqrt (∫ t in s,‖j t‖^2)
  have sub : s ⊆ Icc 0 T := Icc_subset_Icc_left (density_cut_pos hn).le
  have m : MemLp v 2 μ₀ := continuous_density_mem (by unfold v; fun_prop)
  have sz : timeSize T w=D := by
    rw [localized_size measurableSet_Icc sub v]
    simp only [v,Complex.norm_conj,D,s]
  have a := long_mark_cost hn le m
  change markIntegral T w≤_ at a
  have p := bound w (m.indicator measurableSet_Icc)
  have e : (∫ t,w t*j t ∂μ₀)=Complex.ofReal (∫ t in s,‖j t‖^2) := by
    rw [density_localize measurableSet_Icc sub v (fun t z => z*j t) (by simp),
      ←integral_complex_ofReal]
    apply integral_congr_ae; filter_upwards with t
    rw [show v t=conj (j t) from rfl,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have pos : 0≤∫ t in s,‖j t‖^2 := integral_nonneg fun _ => sq_nonneg _
  have sqD : D^2=∫ t in s,‖j t‖^2 := Real.sq_sqrt pos
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,←sqD,sz] at p
  rw [sz] at a
  have d : D≤2*C/Real.sqrt n := by
    rcases (Real.sqrt_nonneg (∫ t in s,‖j t‖^2)).eq_or_lt with h|h
    · change 0=D at h
      rw [←h]; positivity
    apply le_of_mul_le_mul_left _ (show 0<D from h)
    calc
      _ = D^2 := (sq D).symm
      _ ≤ _ := p.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) cp)
      _ = _ := by ring
  change (∫ t in s,‖j t‖^2)≤_
  rw [←sqD,←Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),←div_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) d _

end
end SlabHeat3D
