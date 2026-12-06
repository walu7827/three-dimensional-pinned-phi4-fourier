import SlabHeat3D.Read192Sequence
import SlabHeat3D.Read192Old
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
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
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hd aspect hg in
/-- R22 §2, one old and one new leg on the actual labelled iterate. -/
theorem r22_192_mixed (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (e : MarkLayout (layerPred j+3) (layerPred j+1))
    (hj : 0<j) (mix : mixed192 e) (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      let y := v191 (W n s) B (η/n) x (j+1) t
      Real.sqrt n*(cLength (offset193 u (W n s) 0 e c y)/Real.sqrt (slabVolume n (m n)))
      else 0) atTop (𝓝 0) := by
  have hb := d.trans_le hB
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨w,_,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  have pos := wp η
  refine mixed_sequence192 p a hb cp (show 0≤Real.sqrt 2*(w η/2) by positivity)
    (fun n => η/n) (fun n s => halfSlots (F n (W n s) β l η)) ?_ j hj t e mix c u
  filter_upwards [size,aspect,bound,growing_coupling_small ep H,fourth_boards p a scale]
    with n z ar g₀ small board
  obtain ⟨s,hn⟩ := board
  refine ⟨s,hn,?_,fun r hr => decay n (m n) ar _ (a n) (small _ z) s r hr.1 hr.2⟩
  have v := input_pair_scale (g₀ s η) (1/2)
  rw [show ‖(1/2:ℂ)‖*w η=w η/2 by norm_num; ring] at v
  exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) v)

include scale hd aspect hg in
/-- R22 (192) at layer j+1 ≥ 2, with arbitrary fixed offset and components.
The common site stays free and the norm retains the slab volume. -/
theorem r22_192 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (e : MarkLayout (layerPred j+3) (layerPred j+1))
    (hj : 0<j) (old : ∃ r : Fin 2,3≤(e (.inl r)).val) (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      let y := v191 (W n s) B (η/n) x (j+1) t
      Real.sqrt n*(cLength (offset193 u (W n s) 0 e c y)/Real.sqrt (slabVolume n (m n)))
      else 0) atTop (𝓝 0) := by
  by_cases hit : touchesNew e
  · apply r22_192_mixed p a scale hd aspect g hg ha d hB β l j η t e hj _ c u
    obtain ⟨r,hr⟩ := hit
    obtain ⟨q,hq⟩ := old
    have ne : q≠r := by rintro rfl; exact (not_lt_of_ge hq) hr
    have eq : r.succAbove 0=q := by fin_cases r <;> fin_cases q <;> first | rfl | exact (ne rfl).elim
    exact ⟨r,hr,by rw [eq]; exact hq⟩
  exact r22_192_old p a scale hd aspect g hg ha d hB β l j η t e hit c u

end
end SlabHeat3D.EulerSum
