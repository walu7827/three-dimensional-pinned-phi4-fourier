import SlabHeat3D.PhysicalEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

variable {ι : Type*} [Fintype ι]

theorem packet_diag_bound {u v : ι → ℂ} {C : ℝ} (hc : 0≤C)
    (h : ∀ i,‖u i‖≤C*‖v i‖) : cLength u≤C*cLength v := by
  apply coeff_of_square hc
  unfold cMass
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem packet_sum_bound {α : Type*} (s : Finset α) (v : α → ι → ℂ) :
    cLength (fun i => ∑ j ∈ s,v j i)≤∑ j ∈ s,cLength (v j) := by
  rw [show (fun i => ∑ j ∈ s,v j i)=∑ j ∈ s,v j by funext i; rw [sum_apply]]
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem packet_length_difference (u v : ι → ℂ) :
    |cLength u-cLength v|≤cLength (u-v) := by
  simp only [coeff_length,WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem packet_normal_unit {u : N → ℂ} (hu : cMass u=1) (b : N) (k : WaveCircle) :
    cLength (normalPacket u b k)=1 := by
  have a (j : ℤ) : ‖fourier j k‖=1 := Circle.norm_coe _
  simp only [cLength,cMass,normalPacket,norm_mul,a,mul_one]
  have e : (∑ r : N,‖u (r-b)‖^2)=1 :=
    ((Equiv.subRight b).sum_comp (fun r => ‖u r‖^2)).trans hu
  rw [e,Real.sqrt_one]

def rowPosition (r : N) : ℝ := (r.val:ℝ)/((n:ℝ)+1)

theorem row_position_mem (r : N) : rowPosition r ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold rowPosition; positivity,(div_le_one (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr ?_⟩
  exact_mod_cast r.isLt.le

end
end SlabHeat3D
