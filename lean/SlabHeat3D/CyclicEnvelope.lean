import SlabHeat3D.EnvelopeDecay
import SlabHeat3D.PacketLengthLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "L" => ((n:ℝ)+1)
variable (g : 𝓢(ℝ, ℂ))

open Fin.CommRing

def wrapped (n : ℕ) (r : Fin (n+1)) := periodSum g n r.val

theorem period_sum_translate (x : ℝ) (j : ℤ) :
    periodSum g n (x+L*j)=periodSum g n x := by
  unfold periodSum
  rw [←(Equiv.addLeft j).tsum_eq (fun i : ℤ => layerSample g n (x+L*i))]
  apply tsum_congr
  intro i
  simp only [Equiv.coe_addLeft,Int.cast_add]
  congr 1
  ring

/-- The series defining the frame is absolutely convergent on every
residue, including those beside the seam. Choose the nearer representative. -/
theorem wrapped_summable (hn : 0<n) (r : N) :
    Summable (fun j : ℤ => layerSample g n ((r.val:ℝ)+L*j)) := by
  have a : 0≤(r.val:ℝ) := by positivity
  have b : (r.val:ℝ)<L := by exact_mod_cast r.isLt
  have d : (0:ℝ)<1/2 := by norm_num
  by_cases h : (r.val:ℝ)≤L/2
  · exact (wrap_tail g hn d (x:=r.val) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
  · have s := (wrap_tail g hn d (x:=(r.val:ℝ)-L)
      (abs_le.mpr ⟨by linarith,by linarith⟩)).1
    apply (s.comp_injective (Equiv.addRight (1:ℤ)).injective).congr
    intro j
    simp only [Function.comp_apply,Equiv.coe_addRight,Int.cast_add,Int.cast_one]
    congr 1
    ring

theorem wrapped_cast (t : ℤ) : wrapped g n (t : N)=periodSum g n t := by
  have h : 0<(n:ℤ)+1 := by omega
  have e : (t:ℝ)=((t % ((n:ℤ)+1)).toNat:ℝ)+L*((t/((n:ℤ)+1):ℤ):ℝ) := by
    exact_mod_cast (show t=((t % ((n:ℤ)+1)).toNat:ℤ)+((n:ℤ)+1)*(t/((n:ℤ)+1)) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
      exact (Int.emod_add_mul_ediv _ _).symm)
  rw [wrapped,Fin.val_intCast,Nat.cast_add,Nat.cast_one,e,period_sum_translate]

theorem wrapped_shift (r b : N) (h : ℤ) :
    wrapped g n (r+(h:N)-b)=periodSum g n ((r.val:ℝ)-((b.val:ℝ)-h)) := by
  have t := wrapped_cast (n:=n) g ((r.val:ℤ)+h-b.val)
  push_cast at t
  simpa [sub_sub_eq_add_sub] using t

theorem wrapped_center (r b : N) :
    wrapped g n (r-b)=periodSum g n ((r.val:ℝ)-b.val) := by
  simpa using wrapped_shift g r b 0

theorem period_interior {b : ℕ → ℝ} {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/((n:ℝ)+1)) atTop (𝓝 X)) :
    Tendsto (fun n => cLength ((fun r : Fin (n+1) => periodSum g n ((r.val:ℝ)-b n))-
      openPacket g n (b n))) atTop (𝓝 0) := by
  obtain ⟨δ,d,t⟩ := packet_interior_margin hx hb
  apply packet_far_small ((SchwartzMap.seminorm ℝ 2 0 g/δ^2)*(∑' j : ℤ,1/(j:ℝ)^2))
  filter_upwards [eventually_gt_atTop 0,t] with n hn m
  intro r
  have l : (r.val:ℝ)<(n:ℝ)+1 := by exact_mod_cast r.isLt
  have p : 0≤(r.val:ℝ) := by positivity
  exact (wrap_tail g hn d (x:=(r.val:ℝ)-b n) (abs_le.mpr
    ⟨by linarith [m.2],by linarith [m.1]⟩)).2

end
end SlabHeat3D
