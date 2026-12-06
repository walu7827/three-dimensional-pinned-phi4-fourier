import SlabHeat3D.PacketNormBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}

/-- R6 (51), mass outside any fixed neighbourhood of the limiting centre. -/
theorem normal_concentration (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (k : ℕ → WaveCircle) {δ : ℝ} (d : 0<δ) :
    Tendsto (fun n => cLength (fun r : Fin (n+1) => if dist (rowPosition r) X<δ then 0
      else normalPacket (wrappedWindow g n) (b n) (k n) r)) atTop (𝓝 0) := by
  let v := fun n (r : Fin (n+1)) => if dist (rowPosition r) X<δ then 0
    else openPacket g n (b n).val r*fourier (r.val:ℤ) (k n)
  let u := fun n (r : Fin (n+1)) => if dist (rowPosition r) X<δ then 0
    else normalPacket (wrappedWindow g n) (b n) (k n) r
  have c := packet_center_ratio (b:=fun n => (b n).val) hb
  have h : Tendsto (fun n => cLength (v n)) atTop (𝓝 0) := by
    apply packet_far_small (SchwartzMap.seminorm ℝ 2 0 g/(δ/2)^2)
    filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp c (δ/2) (half_pos d)] with n hn q
    intro r
    unfold v
    split
    · rw [norm_zero]
      have a : 0≤SchwartzMap.seminorm ℝ 2 0 g := apply_nonneg _ _
      positivity
    next far =>
      rw [norm_mul,show ‖fourier (r.val:ℤ) (k n)‖=1 from Circle.norm_coe _,mul_one]
      apply layer_sample_far g hn (half_pos d)
      have t := dist_triangle (rowPosition r) (rowPosition (b n)) X
      change dist (rowPosition (b n)) X<δ/2 at q
      have a : δ/2≤dist (rowPosition r) (rowPosition (b n)) := by linarith
      rw [Real.dist_eq,rowPosition,rowPosition,←sub_div,abs_div,abs_of_pos (by positivity :
        (0:ℝ)<(n:ℝ)+1)] at a
      exact (le_div_iff₀ (by positivity)).mp a
  have t := interior_window g hg hx hb 0
  simp only [Int.cast_zero,add_zero] at t
  have z := t.add h
  rw [zero_add] at z
  apply squeeze_zero (fun _ => coeff_nonneg _) _ z
  intro n
  apply (show cLength (u n)≤cLength (u n-v n)+cLength (v n) by
    simpa using coeff_add (u n-v n) (v n)).trans
  apply add_le_add_left
  rw [←one_mul (cLength ((fun r => wrappedWindow g n (r-b n))-openPacket g n (b n).val))]
  apply packet_diag_bound zero_le_one
  intro r
  simp only [u,v,Pi.sub_apply,one_mul]
  split
  · simp
  · rw [normalPacket,←sub_mul,norm_mul,show ‖fourier (r.val:ℤ) (k n)‖=1 from Circle.norm_coe _,mul_one]

end
end SlabHeat3D
