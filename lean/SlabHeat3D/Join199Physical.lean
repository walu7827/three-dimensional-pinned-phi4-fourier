import SlabHeat3D.Join199Fixed
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

variable {α δ : ℝ}

variable (hl : 0<ℓ)

local notation "A₀" => source190 (m:=m) p a g α δ B
local notation "P₀" => retained200 (m:=m) p a g α δ B
local notation "V₀" => response199 (m:=m) p a g α δ B

include scale hd aspect hg hl in
/-- R22 (200), with the test list fixed. Integrate the signed difference
against the true source first, take the board limsup, then release L. -/
theorem r22_200 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,∀ᶠ n in atTop,
      Integrable (A₀ β l n) ∧ Integrable (V₀ β l L n)) ∧
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖∫ η,A₀ β l n η-V₀ β l L n η‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖∫ η,A₀ β l n η-V₀ β l L n η‖) atTop)
      atTop (𝓝 0) := by
  let f := fun L n => ‖∫ η,A₀ β l n η-V₀ β l L n η‖
  have h := retained_limit199 p a scale hd aspect g hg hl ha d hB β inv l
  have u (r : ℝ) (hr : 0<r) : ∀ᶠ L in atTop,∀ᶠ n in atTop,f L n<r := by
    filter_upwards [retained200_small p a scale hd aspect g hg hl ha d hB β inv l (half_pos hr),h] with L t z
    have v := (tendsto_zero_iff_norm_tendsto_zero.mp z.2.2).eventually_lt_const (half_pos hr)
    filter_upwards [t,z.1,v] with n y i q
    have e := y.2.2
    rw [integral_sub y.1 y.2.1] at e
    rw [integral_sub y.2.1 i] at q
    unfold f
    rw [integral_sub y.1 i]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ η,P₀ β l L n η) _).trans_lt
      ((add_lt_add e q).trans_eq (add_halves r))
  have b : ∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop (f L) :=
    (u 1 zero_lt_one).mono fun _ t => isBoundedUnder_of_eventually_le (t.mono fun _ z => z.le)
  refine ⟨?_,b,tendsto_order.mpr ⟨?_,?_⟩⟩
  · filter_upwards [retained200_small p a scale hd aspect g hg hl ha d hB β inv l zero_lt_one,h] with L t z
    filter_upwards [t,z.1] with n y i
    exact ⟨y.1,i⟩
  · intro r hr
    filter_upwards [b] with L v
    apply hr.trans_le
    apply le_limsup_of_le v
    intro x hx
    obtain ⟨n,hn⟩ := hx.exists
    exact (norm_nonneg _).trans hn
  · intro r hr
    filter_upwards [u _ (half_pos hr)] with L v
    have z : ∀ᶠ n in atTop,0≤f L n := Eventually.of_forall fun _ => norm_nonneg _
    exact (limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le
      (v.mono fun _ y => y.le)).trans_lt (half_lt_self hr)

end
end SlabHeat3D.EulerSum
