import SlabHeat3D.Read193Physical
import SlabHeat3D.Cross198Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "V" => slabVolume n M

open Fin.CommRing

/-- Zero relative displacement retains every site, including both faces. -/
theorem same195 {d : ℕ} (A : Mat) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) :
    offset193 (0,0,0) A 0 e c K=timedRead A 0 e c K := by
  have z : wrapStep n M (0,0,0)=0 := by simp [wrapStep]
  have t (r : Fin 2) (i : I) : rows193 n M (0,0,0) r i=i := by
    fin_cases r <;> simp [rows193,z]
  funext u
  simp [offset193,z,read193,timedRead,readWeight193,readWeight,t]

variable (A : Matrix (Site n M) (Site n M) ℝ) (B ξ : ℝ)
    (x : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "R₀" => growingWindows B n
local notation "w" => paperWeights R₀ (fun _ => 1) ξ

/-- Paper layer l=j+1, with the normalization of R22 §1. -/
def slabV195 (j : ℕ) : symmetricTensors J (layerPred j+3) :=
  ⟨((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerY A R₀ w x (j+1),by
    rw [←propagated191 A B ξ x j]
    intro σ u
    apply Complex.ext
    · change (Complex.re ∘ symSlots _) _=(Complex.re ∘ symSlots _) _
      rw [(sym_slots_parts _).1]
      exact slot_sym_symmetric _ σ u
    · change (Complex.im ∘ symSlots _) _=(Complex.im ∘ symSlots _) _
      rw [(sym_slots_parts _).2]
      exact slot_sym_symmetric _ σ u⟩

theorem layer195 (j : ℕ) {b : ℝ}
    (h : ∀ t,layerSize (v191 A B ξ x (j+1) t)≤b) :
    layerSize (slabV195 A B ξ x j).val≤(Fintype.card (Path191 (j+1)):ℝ)*b := by
  simp only [slabV195]
  rw [←propagated191]
  refine (sym_layer_size _).trans ((sum_size198 _).trans ?_)
  simpa only [card_univ,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ b (fun t _ => h t)

theorem pairs195 (j : ℕ) {b : ℝ} (hb : 0≤b)
    (h : ∀ t,∀ e : MarkLayout (layerPred j+3) (layerPred j+1),∀ c,
      cLength (offset193 (0,0,0) A 0 e c (v191 A B ξ x (j+1) t))/Real.sqrt V≤b) :
    pairAtZero A⁻¹ (slabV195 A B ξ x j).val≤(Fintype.card (Path191 (j+1)):ℝ)*b := by
  simp only [slabV195]
  rw [←propagated191,←pair_time_zero]
  refine (sym_slots_pair _ _ _).trans (pair_at_time_le _ _ _ (by positivity) ?_)
  intro s p q
  rw [timed_read_total]
  have vp : 0<Real.sqrt V := Real.sqrt_pos.mpr slab_volume_pos
  rw [div_le_iff₀ vp,mul_assoc]
  let f := fun t => timedRead A 0 (pairLayout s) ![p,q] (v191 A B ξ x (j+1) t)
  have r (t) : cLength (f t)≤b*Real.sqrt V := by
    apply (div_le_iff₀ vp).mp
    have a := h t (pairLayout s) ![p,q]
    rw [same195] at a
    exact a
  simpa only [card_univ,←sum_apply] using coeff_sum univ f _ (fun t _ => r t)

end
end SlabHeat3D.EulerSum
