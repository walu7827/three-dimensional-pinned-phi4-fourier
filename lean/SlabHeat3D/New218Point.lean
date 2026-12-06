import SlabHeat3D.New218Contact
import SlabHeat3D.New218Move
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {k : ℕ} {D₀ : ℝ}
variable (P Q : RealPoly211) (σ : Equiv.Perm (Fin (k+3))) (e : LegPair (k+3))
    (hit : latest196 σ e)
    (x v : ∀ n,3*ε n<ν^4 → ℝ → ComplexSlots (SlabCoord (Site n (m n))) (k+1))
    (h : ∀ᶠ n in atTop,∀ s,Curve218 B D₀ (x n s) (v n s))
local notation "U" => fun n s (t : ℝ) => NormedSpace.exp (t • drift214 (W n s) (ε n) P Q)

include scale hd aspect hit h in
theorem bare_clock218 (hb : 0<B) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      read218 p (a n) s B (leg218 (W n s) σ e ∘ born218 (W n s) (propMatrix192 (W n s) t) k ∘ x n s)
      else 0) atTop (𝓝 0) := by
  have q (b c : Bool) := contact_limit213 p a scale hd aspect hb ht b c
    (fun n s => tailMap218 (W n s) t k ∘ x n s)
    (fun n s => tailMap218 (W n s) t k ∘ v n s)
    (by positivity : 0≤B*D₀^2) (by
      filter_upwards [h] with n j s
      exact tails_bound218 p (a n) s hb.le ht (j s))
  have z := ((q true false).add (q false true)).const_smul (-1:ℝ)
  rw [add_zero,smul_zero] at z
  refine z.congr' ?_
  filter_upwards [fourth_boards p a scale,h] with n u j
  obtain ⟨s,hn⟩ := u
  simp only [dif_pos s]
  exact (contact_clock218 p (a n) s hn hb.le t σ e hit (curve_cont218 (j s))).symm

include scale hd aspect hit h in
theorem full_clock218 (hb : 0<B) (dp : 0≤D₀) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      read218 p (a n) s B (leg218 (W n s) σ e ∘ born218 (W n s) (U n s t) k ∘ x n s)
      else 0) atTop (𝓝 0) := by
  have z := bare_clock218 p a scale hd aspect σ e hit x v h hb ht
  obtain ⟨L,lp,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  have small : Tendsto (fun n => ε n^2*t) atTop (𝓝 0) := by
    simpa using ((coupling198 a scale).pow 2).mul_const t
  have err := (small.const_mul (movePair218 ν L D₀ k)).const_mul (readCost218 B k)
  rw [mul_zero,mul_zero] at err
  have lim := err.add z.norm
  rw [norm_zero,add_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  · filter_upwards [fourth_boards p a scale,h,op,budget218 a scale ν k,
      small.eventually_le_const zero_lt_one] with n u j o sm st
    obtain ⟨s,hn⟩ := u
    simp only [dif_pos s]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (move_clock218 p (a n) s hn hb.le sm P Q σ e ht st lp (o s) dp (j s)) le_rfl)

end
end SlabHeat3D.EulerSum
