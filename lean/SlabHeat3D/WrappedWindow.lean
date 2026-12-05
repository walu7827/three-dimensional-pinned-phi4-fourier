import SlabHeat3D.CyclicEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
variable (g : 𝓢(ℝ, ℂ))

theorem packet_layers_top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

/-- Translation is a permutation, so any one interior sequence suffices
to determine the normalization, also for centres at the wall. -/
theorem wrapped_length (hg : (∫ x,‖g x‖^2)=1) :
    Tendsto (fun n => cLength (wrapped g n)) atTop (𝓝 1) := by
  let b : ∀ n,Fin (n+1) := fun n => ⟨n/2,by omega⟩
  have hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/((n:ℝ)+1)) atTop (𝓝 (1/2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      packet_layers_top
    apply squeeze_zero (fun _ => norm_nonneg _) _ t
    intro n
    have a : 2*((b n).val:ℝ)≤n := by exact_mod_cast (show 2*(b n).val≤n by dsimp [b]; omega)
    have c : (n:ℝ)≤2*((b n).val:ℝ)+1 := by
      exact_mod_cast (show n≤2*(b n).val+1 by dsimp [b]; omega)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> field_simp <;> linarith
  have hx : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have t := packet_length_transfer (period_interior g hx hb) (open_packet_length g hg hx hb)
  apply t.congr
  intro n
  simp_rw [←wrapped_center]
  unfold cLength cMass
  exact congrArg Real.sqrt ((Equiv.subRight (b n)).sum_comp (fun r => ‖wrapped g n r‖^2))

def wrappedWindow (n : ℕ) (r : Fin (n+1)) :=
  (cLength (wrapped g n):ℂ)⁻¹*wrapped g n r

theorem wrapped_unit (hg : (∫ x,‖g x‖^2)=1) :
    ∀ᶠ n in atTop,cMass (wrappedWindow g n)=1 := by
  filter_upwards [(wrapped_length g hg).eventually_const_lt zero_lt_one] with n hn
  rw [←c_length_sq]
  unfold wrappedWindow
  rw [length_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
    inv_mul_cancel₀ hn.ne',one_pow]

theorem wrapped_normalization_error (hg : (∫ x,‖g x‖^2)=1) :
    Tendsto (fun n => cLength (wrappedWindow g n-wrapped g n)) atTop (𝓝 0) := by
  have h := wrapped_length g hg
  have t := (((h.ofReal.inv₀ (by simp)).sub_const 1).norm).mul h
  norm_num at t
  apply t.congr
  intro n
  rw [←length_mul]
  congr 1
  funext r
  simp [wrappedWindow,sub_mul]

end
end SlabHeat3D
