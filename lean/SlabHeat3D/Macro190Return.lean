import SlabHeat3D.Right154Middle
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

include scale hd aspect hg hl in
/-- Retain the eventual bound inside the proof of (119) while applying
(128), the exact exchange, and (154). This supplies boundedness for the
real size limsup in (190), with the same frequency choice for all lists. -/
theorem return190 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (tracks : ∀ u,TracksProduct (m:=m) p a hl g u (β u))
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (lower154 (m:=m) p a g α δ B β l) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,middle148Error (m:=m) p a g α δ B β l n <
        ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
  obtain ⟨i,v⟩ := r14_128 p a scale hd aspect hl g hg ha d hB β l
  have u := v.norm
  rw [norm_zero] at u
  have step (r : ℝ) (hr : 0<r) :
      ∀ᶠ n in atTop,Integrable (sixthIntegrand (m:=m) p a g α δ B β l n) ∧
        middleSixError (m:=m) p a g α δ B β l n <
          ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
    filter_upwards [physical_total_return p a scale hl hd aspect g hg ha d hB tracks l _
      (half_pos hr),i,u.eventually_lt_const (half_pos hr)] with n b j k
    obtain ⟨s,hn,_,_,m₀,e⟩ := b
    obtain ⟨t,w₀⟩ := sixth_substitution (α:=α) (δ:=δ) p a g (d.le.trans hB) β l s hn m₀ j
    exact ⟨t,w₀.trans_lt ((add_lt_add e k).trans_eq (by rw [add_assoc,add_halves]))⟩
  have w := middle148_substitute p a scale hl g ha d hB inv l ((step 1 one_pos).mono fun _ h => h.1)
  constructor
  · apply right154_limit p a scale hd aspect g hg hl ha d hB β inv
    filter_upwards [w] with n h
    obtain ⟨s,_,k,_⟩ := h
    have eq : lower154 (m:=m) p a g α δ B β l n=
        lower148 (W n s) ν (ε n) (B*n) (F n (W n s) β l) :=
      funext fun _ => dif_pos s
    rw [eq]
    exact k
  intro r hr
  filter_upwards [w,step r hr] with n h k
  obtain ⟨_,_,_,eq⟩ := h
  exact eq ▸ k.2

end
end SlabHeat3D.EulerSum
