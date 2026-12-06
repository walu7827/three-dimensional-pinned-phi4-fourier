import SlabHeat3D.Triple213Finite
import SlabHeat3D.Triple213Error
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

include scale hd aspect in
/-- R24 (218), third line, at a fixed propagation time after the two
fresh reads. Remove the spatial cutoffs on both the input and its
velocity. Integration and the dressed tower estimates are separate. -/
theorem contact_limit213 (hb : 0<B) {t : ℝ} (ht : 0≤t) (b c : Bool)
    (x d : ∀ n,3*ε n<ν^4 → ℝ → E n) {L₀ : ℝ} (lp : 0≤L₀)
    (h : ∀ᶠ n in atTop,∀ s,tails213 B L₀ (x n s) (d n s)) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let U := W n s
      slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n) U
        (symSlots (contact196 U (freshMatrix192 U t b) (freshMatrix192 U t c)
          (Matrix.of (initialReading U t)) (x n s r)))) else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨C,cp,third⟩ := third_rows196 (m:=m) p a ht
  let K := testCost213 B L₀ k*readingScale ν^4*(C+(readingScale ν^2+1))
  have kp : 0≤K := by unfold K testCost213; positivity
  apply Metric.tendsto_nhds.mpr
  intro e he
  let δ := min 1 ((e/2)/(K+1))
  have dp : 0<δ := by unfold δ; positivity
  have err : δ*K<e/2 := (mul_lt_mul_of_pos_left (lt_add_one K) dp).trans_le
    ((le_div_iff₀ (by positivity : 0<K+1)).mp (min_le_right _ _))
  obtain ⟨r,first⟩ := fresh_approx192 p ht dp
  obtain ⟨l,last⟩ := third δ dp
  choose F fr ef using fun n (s : 3*ε n<ν^4) => first n (m n) (a n) s b
  let good := fun n => ∀ s,∃ L : Rowsₙ n,near192 id site192 l L ∧ ‖L‖≤C ∧
    ‖Matrix.of (initialReading (W n s) t)‖≤C ∧
    ‖Matrix.of (initialReading (W n s) t)-oldRow192 (W n s) L‖≤δ
  let L := fun n s => if h : good n then (h s).choose else (0 : Rowsₙ n)
  have chosen (n : ℕ) (v : good n) (s : 3*ε n<ν^4) :
      near192 id site192 l (L n s) ∧ ‖L n s‖≤C ∧
      ‖Matrix.of (initialReading (W n s) t)‖≤C ∧
      ‖Matrix.of (initialReading (W n s) t)-oldRow192 (W n s) (L n s)‖≤δ := by
    simp only [L,dif_pos v]
    exact (v s).choose_spec
  have fn (n : ℕ) (s : 3*ε n<ν^4) : ‖F n s‖≤readingScale ν^2+1 := by
    let A := freshMatrix192 (W n s) t b
    have u := norm_sub_le A (A-F n s)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add (fresh_norm196 p (a n) s ht b) ((ef n s).trans (min_le_left _ _)))
  have lim := finite_contact213 p a scale hd aspect hb r l F
    (fun n s => freshMatrix192 (W n s) t c) L x d
    (C:=(readingScale ν^2+1)*readingScale ν^2*C) (by positivity) lp (by
      filter_upwards [last,h] with n j g
      intro s
      obtain ⟨w,v,_,_⟩ := chosen n j s
      refine ⟨fr n s,w,?_,g s⟩
      exact mul_le_mul (mul_le_mul (fn n s) (fresh_norm196 p (a n) s ht c)
        (norm_nonneg _) (by positivity)) v (norm_nonneg _) (by positivity))
  filter_upwards [last,h,fourth_boards p a scale,small199 (ν:=ν) a scale (k+4),
    Metric.tendsto_nhds.mp lim _ (half_pos he)] with n j g z sm w
  obtain ⟨s,hn⟩ := z
  obtain ⟨_,_,u,v⟩ := chosen n j s
  simp only [dif_pos s,dist_zero_right] at w ⊢
  simp_rw [←grade_eq213 p (a n) s]
  have q := contact_error213 p (a n) s hn hb (sm (k+4) (by simp)) lp
    (g s) ht b c (fn n s) (ef n s) u v
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add (q.trans_lt err) w).trans_eq (add_halves e))

end
end SlabHeat3D.EulerSum
