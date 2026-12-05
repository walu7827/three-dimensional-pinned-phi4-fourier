import SlabHeat3D.EnvelopeDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "W" => packetWidth n
local notation "L" => ((n:ℝ)+1)
variable (g : 𝓢(ℝ, ℂ))

open Fin.CommRing

private theorem carrier_inside (r : N) (h : ℤ)
    (lo : 0≤(r.val:ℝ)+h) (hi : (r.val:ℝ)+h<L) (k : WaveCircle) :
    fourier ((r+(h:N)).val:ℤ) k=fourier h k*fourier (r.val:ℤ) k := by
  have l : 0≤(r.val:ℤ)+h := by exact_mod_cast lo
  have u : (r.val:ℤ)+h<((n+1:ℕ):ℤ) := by exact_mod_cast hi
  have e : (((r.val:ℤ)+h:ℤ):N)=r+h := by push_cast; simp
  rw [←e,Fin.val_intCast,Int.emod_eq_of_lt l u,Int.toNat_of_nonneg l,fourier_add,mul_comm]

/-- A continuous normal frequency need not be on the finite Fourier grid.
A jump of its phase across the cyclic seam only sees a distant sample. -/
theorem carrier_seam_bound (hn : 0<n) {δ b : ℝ} (hd : 0<δ)
    (l : δ*L≤b) (u : b≤(1-δ)*L) (h : ℤ) (hh : |(h:ℝ)|≤δ/2*L)
    (r : N) (k : WaveCircle) :
    ‖openPacket g n b r*fourier ((r+(h:N)).val:ℤ) k-
      fourier h k*(openPacket g n b r*fourier (r.val:ℤ) k)‖≤
      (2*(SchwartzMap.seminorm ℝ 2 0 g/(δ/2)^2))*(W/L)^2/Real.sqrt W := by
  by_cases far : δ/2*L≤|(r.val:ℝ)-b|
  · have p := layer_sample_far g hn (half_pos hd) far
    apply (norm_sub_le _ _).trans
    have a (j : ℤ) : ‖fourier j k‖=1 := Circle.norm_coe _
    simp only [norm_mul,a,mul_one,one_mul,openPacket]
    exact (add_le_add p p).trans_eq (by ring)
  · have t := abs_lt.mp (lt_of_not_ge far)
    have s := abs_le.mp hh
    rw [carrier_inside r h (by linarith) (by linarith),
      show openPacket g n b r*(fourier h k*fourier (r.val:ℤ) k)=
        fourier h k*(openPacket g n b r*fourier (r.val:ℤ) k) by ring,sub_self,norm_zero]
    have a : 0≤SchwartzMap.seminorm ℝ 2 0 g := apply_nonneg _ _
    positivity

end
end SlabHeat3D
