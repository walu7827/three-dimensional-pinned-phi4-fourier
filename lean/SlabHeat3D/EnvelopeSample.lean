import SlabHeat3D.PacketMesh
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.PSeries
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "W" => packetWidth n
variable (g : 𝓢(ℝ, ℂ))

/-- R6 §2, before multiplying by the carrier and the transverse factors. -/
def layerSample (n : ℕ) (x : ℝ) : ℂ :=
  g (x/packetWidth n)/(Real.sqrt (packetWidth n):ℂ)

def openPacket (n : ℕ) (b : ℝ) (r : Fin (n+1)) :=
  layerSample g n ((r.val:ℝ)-b)

theorem layer_sample_norm (x : ℝ) :
    ‖layerSample g n x‖=‖g (x/W)‖/Real.sqrt W := by
  simp [layerSample,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem envelope_lipschitz (x y : ℝ) :
    ‖g x-g y‖≤SchwartzMap.seminorm ℝ 0 1 g*|x-y| := by
  have hd (z : ℝ) : ‖deriv g z‖≤SchwartzMap.seminorm ℝ 0 1 g := by
    simpa using g.le_seminorm' ℝ 0 1 z
  rw [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => g.differentiable z)
    (fun z _ => hd z) convex_univ (mem_univ y) (mem_univ x)

theorem open_packet_length (hg : (∫ x,‖g x‖^2)=1)
    {b : ℕ → ℝ} {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/((n:ℝ)+1)) atTop (𝓝 X)) :
    Tendsto (fun n => cLength (openPacket g n (b n))) atTop (𝓝 1) := by
  let A := SchwartzMap.seminorm ℝ 0 0 g
  let D := SchwartzMap.seminorm ℝ 0 1 g
  have a : 0≤A := (norm_nonneg _).trans (g.norm_le_seminorm ℝ 0)
  have d : 0≤D := apply_nonneg _ _
  have lip (x y : ℝ) : |‖g x‖^2-‖g y‖^2|≤(2*A*D)*|x-y| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_assoc]
    apply mul_le_mul _ ((abs_norm_sub_norm_le _ _).trans (envelope_lipschitz g x y))
      (abs_nonneg _) (by positivity)
    rw [two_mul]
    exact add_le_add (g.norm_le_seminorm ℝ x) (g.norm_le_seminorm ℝ y)
  have m := g.memLp 2 volume
  have h := packet_mesh_limit (g.continuous.norm.pow 2)
    ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
    (show 0≤2*A*D by positivity) lip hx hb
  rw [hg] at h
  have t := h.sqrt
  rw [Real.sqrt_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [cLength,cMass,openPacket,layer_sample_norm,div_pow,
    Real.sq_sqrt (packet_width_pos hn).le]

end
end SlabHeat3D
