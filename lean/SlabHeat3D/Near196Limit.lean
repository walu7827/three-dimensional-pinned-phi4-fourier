import SlabHeat3D.Near196Error
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable {k : ℕ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Rowsₙ" => fun n => Matrix (Iₙ n) (Jₙ n) ℝ

include scale hd aspect in
/-- Remove both finite-distance approximations at fixed propagation
time. No locality or pointwise control is imposed on the old slots. -/
theorem contact_limit196 (hb : 0≤B) (η : ℝ) {t : ℝ} (ht : 0≤t) (b c : Bool)
    (H : ∀ n,3*ε n<ν^4 → Site n (m n) → ComplexSlots (SlabCoord (Site n (m n))) k)
    {T : ℝ} (tp : 0≤T) (mass : ∀ᶠ n in atTop,∀ s,stack194 (fun i => layerSize (H n s i))≤T) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      bracket196 p (a n) s B η (contact196 V (freshMatrix192 V t b) (freshMatrix192 V t c)
        (Matrix.of (initialReading V t)) (H n s)) else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨C,cp,third⟩ := third_rows196 (m:=m) p a ht
  let K := readCost196 B (k+3)*readingScale ν^4*(C+(readingScale ν^2+1))*T
  have kp : 0≤K := by unfold K readCost196; positivity
  apply Metric.tendsto_nhds.mpr
  intro e he
  let δ := min 1 ((e/2)/(K+1))
  have dp : 0<δ := by unfold δ; positivity
  have err : δ*K<e/2 := (mul_lt_mul_of_pos_left (lt_add_one K) dp).trans_le
    ((le_div_iff₀ (by positivity : 0<K+1)).mp (min_le_right _ _))
  obtain ⟨r,first⟩ := fresh_approx192 p ht dp
  obtain ⟨d,last⟩ := third δ dp
  choose F fr ef using fun n (s : 3*ε n<ν^4) => first n (m n) (a n) s b
  let good := fun n => ∀ s,∃ L : Rowsₙ n,near192 id site192 d L ∧ ‖L‖≤C ∧
    ‖Matrix.of (initialReading (W n s) t)‖≤C ∧
    ‖Matrix.of (initialReading (W n s) t)-oldRow192 (W n s) L‖≤δ
  let L := fun n s => if h : good n then (h s).choose else (0 : Rowsₙ n)
  have chosen (n : ℕ) (h : good n) (s : 3*ε n<ν^4) :
      near192 id site192 d (L n s) ∧ ‖L n s‖≤C ∧
      ‖Matrix.of (initialReading (W n s) t)‖≤C ∧
      ‖Matrix.of (initialReading (W n s) t)-oldRow192 (W n s) (L n s)‖≤δ := by
    simp only [L,dif_pos h]
    exact (h s).choose_spec
  have fn (n : ℕ) (s : 3*ε n<ν^4) : ‖F n s‖≤readingScale ν^2+1 := by
    let A := freshMatrix192 (W n s) t b
    have u := norm_sub_le A (A-F n s)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add (fresh_norm196 p (a n) s ht b) ((ef n s).trans (min_le_left _ _)))
  have lim := finite196 p a scale hd aspect hb η r d F
    (fun n s => freshMatrix192 (W n s) t c) L H (T:=T)
    (C:=(readingScale ν^2+1)*readingScale ν^2*C) (by positivity) (by
      filter_upwards [last,mass] with n h g
      intro s
      obtain ⟨l,v,_,_⟩ := chosen n h s
      refine ⟨fr n s,l,?_,g s⟩
      exact mul_le_mul (mul_le_mul (fn n s) (fresh_norm196 p (a n) s ht c)
        (norm_nonneg _) (by positivity)) v (norm_nonneg _) (by positivity))
  filter_upwards [last,mass,board196 (m:=m) p a scale hb η (k+2),
    Metric.tendsto_nhds.mp lim _ (half_pos he)] with n h g z l
  obtain ⟨s,P,w⟩ := z
  obtain ⟨_,_,u,v⟩ := chosen n h s
  simp only [dif_pos s,dist_zero_right,fun X => (w X).1] at l ⊢
  have q := gap196 p (a n) s ht P (fun X => (w X).2) b c (H n s) (g s) (fn n s) (ef n s) u v
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add (q.trans_lt err) l).trans_eq (add_halves e))

end
end SlabHeat3D.EulerSum
