import SlabHeat3D.Tail200Retained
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
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

private theorem limit200 (f : ℕ → ℕ → ℂ)
    (h : ∀ r : ℝ,0<r → ∀ᶠ L in atTop,∀ᶠ n in atTop,‖f L n‖<r) :
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop (fun n => ‖f L n‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖f L n‖) atTop) atTop (𝓝 0) := by
  have b : ∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop (fun n => ‖f L n‖) := by
    filter_upwards [h 1 zero_lt_one] with L u
    exact isBoundedUnder_of_eventually_le (u.mono fun _ t => t.le)
  refine ⟨b,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    filter_upwards [b] with L u
    refine hr.trans_le (le_limsup_of_le u ?_)
    intro x hx
    obtain ⟨n,hn⟩ := hx.exists
    exact (norm_nonneg _).trans hn
  · intro r hr
    filter_upwards [h _ (half_pos hr)] with L u
    have v : ∀ᶠ n in atTop,0≤‖f L n‖ := Eventually.of_forall fun _ => norm_nonneg _
    exact (limsup_le_of_le (isBoundedUnder_of_eventually_ge v).isCoboundedUnder_le
      (u.mono fun _ t => t.le)).trans_lt (half_lt_self hr)

local notation "A" => source190 (m:=m) p a g α δ B
local notation "P" => retained200 (m:=m) p a g α δ B
local notation "G" => fun β l n => ∫ x in Icc 0 B,macroLong n (time190 (m:=m) p a g α δ B β l n) x

include scale hd aspect hg hl

/-- The first step of R22 (200). Cut only after forming the signed
difference on the prescribed input. L is released after the size limit. -/
theorem r22_truncate_200 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,∀ᶠ n in atTop,Integrable (A β l n) ∧ Integrable (P β l L n)) ∧
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖∫ η,A β l n η-P β l L n η‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖∫ η,A β l n η-P β l L n η‖) atTop)
      atTop (𝓝 0) := by
  have h := fun {r : ℝ} (hr : 0<r) => retained200_small p a scale hd aspect g hg hl ha d hB β inv l hr
  refine ⟨?_,limit200 _ (fun _ hr => (h hr).mono fun _ t => t.mono fun _ u => u.2.2)⟩
  exact (h zero_lt_one).mono fun _ t => t.mono fun _ u => ⟨u.1,u.2.1⟩

/-- Return the truncation to precisely the mass in R21 (190). This
leaves a finite sum of true pairings whose cancellation is still needed. -/
theorem mass200_truncate (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖G β l n-(∫ η,P β l L n η)‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖G β l n-(∫ η,P β l L n η)‖) atTop)
      atTop (𝓝 0) := by
  apply limit200
  intro r hr
  have z := source190_mass p a scale hd aspect g hg hl ha d hB β inv l
  have u := (tendsto_zero_iff_norm_tendsto_zero.mp z).eventually_lt_const (half_pos hr)
  filter_upwards [retained200_small p a scale hd aspect g hg hl ha d hB β inv l
    (half_pos hr)] with L t
  filter_upwards [t,u] with n h k
  have e := h.2.2
  rw [integral_sub h.1 h.2.1] at e
  rw [norm_sub_rev] at k
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ η,A β l n η) _).trans_lt
    ((add_lt_add k e).trans_eq (add_halves r))

end
end SlabHeat3D.EulerSum
