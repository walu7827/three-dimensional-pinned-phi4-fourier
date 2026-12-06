import SlabHeat3D.Force152Limit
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
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

def low152Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    let V := W n s
    let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
      prescribedBathGap p ℓ α δ B-N₀ n*((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
        ∫ η,lowRead152 p (a n) s (B*n) A η)‖
  else 0

include scale hd aspect hg hl
theorem removeHigh152 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (interior152 p (a n) s (B*n) (F n (W n s) β l))) :
    (∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (lowRead152 p (a n) s (B*n) (F n (W n s) β l))) ∧
    limsup (interior152Error (m:=m) p a g α δ B β l) atTop=
      limsup (low152Error (m:=m) p a g α δ B β l) atTop := by
  let R := fun n (V : Matrix (Site n (m n)) (Site n (m n)) ℝ) => F n V β l
  let x := boardRead152 (m:=m) p a (errorFamily152 p a B) R
  let y := boardRead152 (m:=m) p a (highFamily152 p a B) R
  have u : Fades128 x := weightedTotal152 p a scale (weightedError152 p a scale hl (d.trans_le hB))
    hd aspect g hg ha d hB β l
  have t : Fades128 y := weightedTotal152 p a scale
    (weightedHigh152 p a scale hl hd aspect (d.trans_le hB)) hd aspect g hg ha d hB β l
  let q := fun n => x n-y n
  have v : Fades128 q := by
    have j := u.2.sub t.2
    rw [sub_zero] at j
    exact ⟨(u.1.and t.1).mono fun _ h => h.1.sub h.2,
      j.congr' ((u.1.and t.1).mono fun _ h => (integral_sub' h.1 h.2).symm)⟩
  have z := ((prefactor128 a scale).mul v.2).norm
  rw [mul_zero,norm_zero] at z
  have step : ∀ᶠ n in atTop,(∃ s : 3*ε n<ν^4,
      Integrable (lowRead152 p (a n) s (B*n) (F n (W n s) β l))) ∧
      |interior152Error (m:=m) p a g α δ B β l n-low152Error (m:=m) p a g α δ B β l n|≤
        ‖N₀ n*(∫ η,q n η)‖ := by
    filter_upwards [i,v.1,fourth_boards p a scale] with n j k hn
    obtain ⟨s,m₀⟩ := j
    let A := F n (W n s) β l
    let X := interior152 p (a n) s (B*n) A
    let Y := lowRead152 p (a n) s (B*n) A
    have e : X=Y+q n := by
      funext η
      simp only [Pi.add_apply,Pi.sub_apply,q,x,y,boardRead152,dif_pos s]
      exact interior152_split p (a n) s hn.2 (mul_nonneg (d.le.trans hB) (Nat.cast_nonneg n)) A η
    have r : Integrable Y := by
      rw [show Y=X-q n by rw [e,add_sub_cancel_right] ]
      exact m₀.sub k
    refine ⟨⟨s,r⟩,?_⟩
    simp only [interior152Error,low152Error,dif_pos s]
    have w : (∫ η,X η)=(∫ η,Y η)+(∫ η,q n η) := by rw [e,integral_add' r k]
    unfold X Y A at w
    rw [w]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [show ∀ b c x y : ℂ,(b-N₀ n*(c+(x+y)))-(b-N₀ n*(c+x))= -(N₀ n*y) from
      fun _ _ _ _ => by ring,norm_neg]
  exact ⟨step.mono fun _ h => h.1,limsupTransfer148
    (fun _ => by unfold interior152Error; split <;> positivity)
    (fun _ => by unfold low152Error; split <;> positivity)
    z (step.mono fun _ h => h.2)⟩

/-- R17 (154) in (119). Only the signed quadratic part of the perturbation
remains alongside the sixth time integral. Keep the prescribed list order. -/
theorem r17_middle_low152 (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let A := F n (W n s) β (prescribedLists p ℓ α δ B j)
        IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n)) ∧
        Integrable (lowRead152 p (a n) s (B*n) A)) ∧
      Tendsto (fun j => limsup
        (low152Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,i,v⟩ := r17_middle_interior p a scale hd aspect g hg hl ha d hB
  have e (j) := removeHigh152 p a scale hd aspect g hg hl ha d hB β (prescribedLists p ℓ α δ B j)
    ((i j).mono fun _ h => ⟨h.choose,h.choose_spec.2⟩)
  refine ⟨β,inv,fun j => ?_,v.congr fun j => (e j).2⟩
  filter_upwards [i j,(e j).1] with n u w
  exact ⟨u.choose,u.choose_spec.1,w.choose_spec⟩

end
end SlabHeat3D.EulerSum
