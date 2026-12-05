import SlabHeat3D.FrequencyProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- Combine (112) after (114) with the signed comparison in (115).
The prefactor scales the error in (115) as well as the high return. -/
theorem return_integral_error {d q c h : ℝ → ℂ} {y a : ℂ} {r K : ℝ}
    (kp : 0<K) (b : ‖a‖≤K) (i : Integrable d) (j : Integrable q)
    (e : ∀ η,h η=d η-q η)
    (u : dist y (a*(∫ η,d η))<r/2)
    (v : ‖(∫ η,q η)+(∫ η,c η)‖<r/2/K) :
    Integrable h ∧ dist y (a*((∫ η,h η)-(∫ η,c η)))<r := by
  rw [show h=fun η => d η-q η from funext e]
  refine ⟨i.sub j,?_⟩
  rw [integral_sub i j]
  refine lt_of_le_of_lt (dist_triangle _ (a*(∫ η,d η)) _) ?_
  have t : dist (a*(∫ η,d η)) (a*((∫ η,d η)-(∫ η,q η)-(∫ η,c η)))<r/2 := by
    rw [dist_eq_norm,←mul_sub,show (∫ η,d η)-((∫ η,d η)-(∫ η,q η)-(∫ η,c η))=
      (∫ η,q η)+(∫ η,c η) by abel,norm_mul]
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ kp).mp v)
  exact (add_lt_add u t).trans_eq (add_halves r)

end
end SlabHeat3D
