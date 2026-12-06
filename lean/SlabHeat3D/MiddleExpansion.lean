import SlabHeat3D.SixthExchange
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

variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable (hl : 0<ℓ)

variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "w" => wrappedWindow g
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (w n) (α*ε n^2) δ B η β l

local notation "N₀" => fun n : ℕ => (ε n:ℂ)^2*((n:ℂ)+1)

/-- The error in (119) after (128) and (148). The last frequency
integral is retained, with its sign and the original prefactor. -/
def middle148Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    let V := W n s
    let A := fun η => totalInput V (w n) (α*ε n^2) δ B η β l
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
      prescribedBathGap p ℓ α δ B-N₀ n*((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
        ∫ η,lower148 V ν (ε n) (B*n) A η)‖
  else 0

include scale hl in
theorem middle148_substitute (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    {β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)} (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,Integrable (sixthIntegrand (m:=m) p a g α δ B β l n)) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let A := F n (W n s) β l
      IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n)) ∧
      Integrable (lower148 (W n s) ν (ε n) (B*n) A) ∧
      middleSixError (m:=m) p a g α δ B β l n=middle148Error (m:=m) p a g α δ B β l n := by
  obtain ⟨_,_,b⟩ := face_density_sequence ha d hB ε scale
  have hb := d.le.trans hB
  filter_upwards [fourth_boards p a scale,i] with n h j
  obtain ⟨s,hn⟩ := h
  have stop (t : ℝ) (ht : B≤t) :
      (∫ η,portPhase η t*faceAngularDensity n (α*ε n^2) δ B η)=0 := by
    simp_rw [mul_comm (portPhase _ _)]
    exact ((b n).2.1 t (hb.trans ht)).trans (face_record_clock_stop _ _ hB ht)
  have late := late148_total (M:=m n) p (a n) s hn hl hb (w n) β inv l (α*ε n^2) δ (b n).1 stop
  have z : sixthIntegrand (m:=m) p a g α δ B β l n=
      fun η => sixthRead (W n s) ν (ε n) (B*n) (η/n) (F n (W n s) β l η) := by
    funext η
    rw [sixthIntegrand,dif_pos s]
  rw [z] at j
  obtain ⟨t,u,e⟩ := exchange148 p (a n) s hn (by positivity : 0≤B*n) (F n (W n s) β l)
    (fun η => total148_sign p (a n) s _ _ _ _ η β l) late j
  refine ⟨s,t,u,?_⟩
  rw [middleSixError,middle148Error,dif_pos s,dif_pos s,z,e]

include scale hd aspect hl hg in
/-- The actual middle-window limit, before the outstanding estimate
(154). Both integrals exist on every sufficiently large board for
each fixed prescribed list. No limit of either term alone is assumed. -/
theorem r17_middle_expansion (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let A := F n (W n s) β (prescribedLists p ℓ α δ B j)
        IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n)) ∧
        Integrable (lower148 (W n s) ν (ε n) (B*n) A)) ∧
      Tendsto (fun j => limsup
        (middle148Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,i,v⟩ := r14_sixth_middle p a scale hd aspect hl g hg ha d hB
  have e (j) := middle148_substitute p a scale hl g ha d hB inv _ (i j)
  refine ⟨β,inv,fun j => ?_,v.congr fun j => limsup_congr ?_⟩
  · filter_upwards [e j] with n h
    obtain ⟨s,t,u,_⟩ := h
    exact ⟨s,t,u⟩
  · filter_upwards [e j] with n h
    obtain ⟨_,_,_,q⟩ := h
    exact q

end
end SlabHeat3D.EulerSum
