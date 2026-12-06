import SlabHeat3D.Triple213Contact
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}
variable {k : ℕ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
local notation "Iₙ" => fun n => Site n (m n)
local notation "E" => fun n => (Iₙ n → ComplexSlots (J n) k)
local notation "Rowsₙ" => fun n => Matrix (Iₙ n) (J n) ℝ
local notation "Matₙ" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ

include scale hd aspect in
/-- Reassemble the two finite offset sums of (196) inside the time
functional of (218). The masks also act on the time velocity. -/
theorem finite_contact213 (hb : 0<B) (r l : ℕ)
    (F G : ∀ n,3*ε n<ν^4 → Matₙ n) (L : ∀ n,3*ε n<ν^4 → Rowsₙ n)
    (x d : ∀ n,3*ε n<ν^4 → ℝ → E n) {C K : ℝ} (cp : 0≤C) (kp : 0≤K)
    (h : ∀ᶠ n in atTop,∀ s,range192 r (F n s) ∧ near192 id site192 l (L n s) ∧
      ‖F n s‖*‖G n s‖*‖L n s‖≤C ∧ tails213 B K (x n s) (d n s)) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      slabRead ν 1 (ε n) B (fun t => gradeMap213 p (a n) s
        (contactMap213 (W n s) (F n s) (G n s) (oldRow192 (W n s) (L n s)) (x n s t)))
      else 0) atTop (𝓝 0) := by
  let f := fun u v b n => if s : 3*ε n<ν^4 then
    slabRead ν 1 (ε n) B (fun t => gradeMap213 p (a n) s
      (offsetMap213 (W n s) r l (F n s) (G n s) (L n s) u v b (x n s t))) else 0
  have lim (u v : RelativeStep) (b : Bool) : Tendsto (f u v b) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hp
    filter_upwards [h,marked_small213 (m:=m) (k:=k) p a scale hd aspect hb
      (mul_nonneg (sq_nonneg C) kp) hp] with n q z
    obtain ⟨s,_,e⟩ := z
    obtain ⟨_,_,w,t⟩ := q s
    have g := shifted_time213 hb.le t u (weight196 r l (F n s) (G n s) (L n s) u v b)
      cp (fun i => (shift_weight213 _ _ _ _ _ _ _ _ i).trans w)
    have j := e (shift192 n (m n) v ∘ shift192 n (m n) u) b _ _ g
    simp_rw [←grade_eq213 p (a n) s] at j
    simp only [f,dif_pos s,dist_zero_right]
    exact j
  have t := tendsto_finset_sum (box192 r) fun u _ => tendsto_finset_sum (box192 l) fun v _ =>
    tendsto_finset_sum univ fun b _ => lim u v b
  simp only [sum_const_zero] at t
  refine t.congr' ?_
  filter_upwards [h,fourth_boards p a scale] with n q z
  obtain ⟨s,hn⟩ := z
  obtain ⟨fr,ll,_,w⟩ := q s
  simp only [f,dif_pos s]
  let P := timeRead213 p (a n) s hn hb.le w.1
  change (∑ u ∈ box192 r,∑ v ∈ box192 l,∑ b,
    P (offsetMap213 (W n s) r l (F n s) (G n s) (L n s) u v b))=
    P (contactMap213 (W n s) (F n s) (G n s) (oldRow192 (W n s) (L n s)))
  simp only [contact_sum213 _ _ fr ll,map_sum]

end
end SlabHeat3D.EulerSum
