import SlabHeat3D.Multi194Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {h R : ℝ}

/-- Choose the distance before the accuracy of the separated readings.
The frequency envelope and the board are quantified last. -/
theorem cutoff194 {D C F G t : ℝ} (dp : 0<D) (cp : 0≤C) (fp : 0≤F)
    (tp : 0<t) :
    ∃ r : ℕ,∃ u : ℝ,0<u ∧ ∀ b z : ℝ,0≤b → z≤G*b →
      C*(Real.sqrt (count194 r)*(F*(u*b))+Real.exp (-D*r)*z)≤t*b := by
  have lim : Tendsto (fun r : ℕ => Real.exp (-D*r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos dp))
  have small : ∀ᶠ r : ℕ in atTop,C*(Real.exp (-D*r)*G)≤t/2 := by
    apply ((lim.mul_const G).const_mul C).eventually_le_const
    simpa using half_pos tp
  obtain ⟨r,hr⟩ := small.exists
  let A := C*Real.sqrt (count194 r)*F
  have ap : 0≤A := by unfold A; positivity
  let u := (t/2)/(A+1)
  have up : 0<u := by unfold u; positivity
  have eq : u*(A+1)=t/2 := div_mul_cancel₀ _ (by positivity)
  have near : A*u≤t/2 := by linarith only [eq,up]
  refine ⟨r,u,up,fun b z bp le => ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le)) cp).trans ?_
  have h := mul_le_mul_of_nonneg_right (add_le_add near hr) bp
  unfold A at h
  linarith only [h]

end
end SlabHeat3D.EulerSum
