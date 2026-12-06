import SlabHeat3D.End152Limit
import SlabHeat3D.End152Balance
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
local notation "N₀" => fun n : ℕ => (ε n:ℂ)^2*((n:ℂ)+1)
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

def interior152Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    let V := W n s
    let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
      prescribedBathGap p ℓ α δ B-N₀ n*((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
        ∫ η,interior152 p (a n) s (B*n) A η)‖
  else 0

include scale hd aspect hg hl
theorem removeEndpoints152 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (sameOnly148 (W n s) ν (ε n) (B*n) (F n (W n s) β l))) :
    (∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (interior152 p (a n) s (B*n) (F n (W n s) β l))) ∧
    limsup (sameOnly148Error (m:=m) p a g α δ B β l) atTop=
      limsup (interior152Error (m:=m) p a g α δ B β l) atTop := by
  let q := boardInitial152 (m:=m) p a g α δ B β l
  have v : Fades128 q := r17_initial152 p a scale hd aspect g hg hl ha d hB β inv l
  have z := ((prefactor128 a scale).mul v.2).norm
  rw [mul_zero,norm_zero] at z
  have step : ∀ᶠ n in atTop,(∃ s : 3*ε n<ν^4,
      Integrable (interior152 p (a n) s (B*n) (F n (W n s) β l))) ∧
      |sameOnly148Error (m:=m) p a g α δ B β l n-interior152Error (m:=m) p a g α δ B β l n|≤
        ‖N₀ n*(∫ η,q n η)‖ := by
    filter_upwards [i,v.1,positive152 a scale hl,fourth_boards p a scale] with n j k hp hn
    obtain ⟨s,m₀⟩ := j
    let A := F n (W n s) β l
    let X := sameOnly148 (W n s) ν (ε n) (B*n) A
    let Y := interior152 p (a n) s (B*n) A
    let Z := end152 p (a n) s (fun η => Matrix.of (A η)) (B*n)
    have t : Integrable Z ∧ (∫ η,Z η)=0 :=
      r17_end152 p (a n) s hn.2 hl (mul_nonneg ha.le (sq_nonneg _)) d hB _ β inv l
    have e : X=Z-q n+Y := by
      funext η
      simp only [Pi.add_apply,Pi.sub_apply,q,boardInitial152,dif_pos s]
      exact endpoint152_balance p (a n) s hp hn.2
        (mul_nonneg (d.le.trans hB) (Nat.cast_nonneg n)) A η
    have r : Integrable Y := by
      rw [show Y=X-(Z-q n) by rw [e,add_sub_cancel_left] ]
      exact m₀.sub (t.1.sub k)
    refine ⟨⟨s,r⟩,?_⟩
    simp only [sameOnly148Error,interior152Error,dif_pos s]
    have w : (∫ η,X η)=0-(∫ η,q n η)+(∫ η,Y η) := by
      rw [e,integral_add' (t.1.sub k) r,integral_sub' t.1 k,t.2]
    unfold X Y A at w
    rw [w]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    congr 1
    ring
  exact ⟨step.mono fun _ h => h.1,limsupTransfer148
    (fun _ => by unfold sameOnly148Error; split <;> positivity)
    (fun _ => by unfold interior152Error; split <;> positivity)
    z (step.mono fun _ h => h.2)⟩

/-- R17 (154) in (119). The terminal integral is zero on each board.
The initial face trace vanishes in the size limit for each fixed list. -/
theorem r17_middle_interior (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let A := F n (W n s) β (prescribedLists p ℓ α δ B j)
        IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n)) ∧
        Integrable (interior152 p (a n) s (B*n) A)) ∧
      Tendsto (fun j => limsup
        (interior152Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,i,v⟩ := r17_middle_same_only p a scale hd aspect g hg hl ha d hB
  have e (j) := removeEndpoints152 p a scale hd aspect g hg hl ha d hB β inv (prescribedLists p ℓ α δ B j)
    ((i j).mono fun _ h => ⟨h.choose,h.choose_spec.2⟩)
  refine ⟨β,inv,fun j => ?_,v.congr fun j => (e j).2⟩
  filter_upwards [i j,(e j).1] with n u w
  exact ⟨u.choose,u.choose_spec.1,w.choose_spec⟩

end
end SlabHeat3D.EulerSum
