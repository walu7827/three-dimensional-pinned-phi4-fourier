import SlabHeat3D.PolynomialPacketAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι]

def packetResidual (A : ι → ι → ℂ) (f : ℂ) (v : ι → ℂ) :=
  fun i => (∑ j,A i j*v j)-f*v i

theorem packet_action_bound {A : ι → ι → ℂ} (ha : PairBound A (1/2)) (v : ι → ℂ) :
    cLength (fun i => ∑ j,A i j*v j)≤(1/2)*cLength v := by
  apply coeff_of_square (by norm_num)
  simpa only [mul_comm (v _)] using input_row_mass (by norm_num : (0:ℝ)≤1/2) (pair_transpose ha) v

theorem packet_residual_transfer {A : ι → ι → ℂ} (ha : PairBound A (1/2))
    (f c : ℂ) (hc : ‖c‖=1) (v w : ι → ℂ) :
    cLength (packetResidual A f w)≤
      (1/2+‖f‖)*cLength (w-c • v)+cLength (packetResidual A f v) := by
  let d := w-c • v
  have e : packetResidual A f w=packetResidual A f d+c • packetResidual A f v := by
    funext i
    simp only [packetResidual,d,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_sub,sum_sub_distrib,mul_left_comm (A _ _) c,←mul_sum]
    ring
  have h : cLength (packetResidual A f d)≤(1/2+‖f‖)*cLength d := by
    rw [add_mul]
    exact (coeff_sub (fun i => ∑ j,A i j*d j) (f • d)).trans
      (add_le_add (packet_action_bound ha d) (coeff_smul f d).le)
  rw [e]
  apply (coeff_add _ _).trans
  rw [coeff_smul,hc,one_mul]
  exact add_le_add_left h _

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}

/-- Transfer (50) from the unwrapped R6 initial vector to the periodic frame
using (44). The propagation hypothesis remains explicit. -/
theorem face_packet_transfer (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (s : Bool) (k : ℝ) (f : ℂ)
    {A : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
    (ha : ∀ᶠ n in atTop,PairBound (A n) (1/2))
    (h50 : Tendsto (fun n => cLength (packetResidual (A n) f
      (initialSlabPacket g (b n) (p n) s k))) atTop (𝓝 0)) :
    Tendsto (fun n => cLength (packetResidual (A n) f
      (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))))) atTop (𝓝 0) := by
  have t := ((frame_initial_limit g hg hx hb p s k).const_mul (1/2+‖f‖)).add h50
  rw [mul_zero,zero_add] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ t
  filter_upwards [ha] with n h
  exact packet_residual_transfer h f (fourier ((b n).val:ℤ) (k:WaveCircle)) (Circle.norm_coe _) _ _

end
end SlabHeat3D
