import SlabHeat3D.Four148Total
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

section
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S

/-- The only lower terms left in (119) are the full quartic correction
and the same-site quadratic of (149)–(152). Keep their signed sum. -/
def quarticSame148 (V : Matrix S S ℝ) (ν ε T : ℝ) (A : ℝ → J → J → ℂ) (η : ℝ) :=
  let μ := gibbs n M ν 1 ε
  let X := raw148 V (Matrix.of (A η)) 0 T (η/n)
  let B := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
  B (energyAppellTensor V μ (collect148 X (inside148 V μ (referenceGibbs V)) 4))+
    B (wick152 V (same152 V μ (Matrix.of (A η)) 0 T (η/n)))
end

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

def quarticSame148Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    let V := W n s
    let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
      prescribedBathGap p ℓ α δ B-N₀ n*((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
        ∫ η,quarticSame148 V ν (ε n) (B*n) A η)‖
  else 0

include scale hd aspect hg
theorem removeMixed148 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (remaining148 (W n s) ν (ε n) (B*n) (F n (W n s) β l))) :
    (∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Integrable (quarticSame148 (W n s) ν (ε n) (B*n) (F n (W n s) β l))) ∧
    limsup (reduced148Error (m:=m) p a g α δ B β l) atTop=
      limsup (quarticSame148Error (m:=m) p a g α δ B β l) atTop := by
  have hb := d.le.trans hB
  let f := fun r => boardMixed148 (m:=m) p a r (fun _ => 0) B (fun n V => F n V β l)
  let q := fun n η => f 2 n η+f 3 n η
  have fades (r : ℕ) (hr : r=2 ∨ r=3) : Fades128 (f r) :=
    r17_mixed_total (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
      (Eventually.of_forall fun n => by positivity) hd aspect g hg hr ha d hB β l
  have v : Fades128 q := (fades 2 (.inl rfl)).add (fades 3 (.inr rfl))
  have z := ((prefactor128 a scale).mul v.2).norm
  rw [mul_zero,norm_zero] at z
  have step : ∀ᶠ n in atTop,(∃ s : 3*ε n<ν^4,
      Integrable (quarticSame148 (W n s) ν (ε n) (B*n) (F n (W n s) β l))) ∧
      |reduced148Error (m:=m) p a g α δ B β l n-quarticSame148Error (m:=m) p a g α δ B β l n|≤
        ‖N₀ n*(∫ η,q n η)‖ := by
    filter_upwards [i,v.1] with n j k
    obtain ⟨s,m₀⟩ := j
    let A := F n (W n s) β l
    let X := remaining148 (W n s) ν (ε n) (B*n) A
    let Y := quarticSame148 (W n s) ν (ε n) (B*n) A
    have e : X=Y+q n := by
      funext η
      simp only [X,Y,q,f,boardMixed148,dif_pos s,Pi.add_apply,remaining148,quarticSame148,
        mixedRead148,add_assoc]
      rfl
    have r : Integrable Y := by
      rw [show Y=X-q n by rw [e,add_sub_cancel_right] ]
      exact m₀.sub k
    refine ⟨⟨s,r⟩,?_⟩
    simp only [reduced148Error,quarticSame148Error,dif_pos s]
    have w : (∫ η,X η)=(∫ η,Y η)+(∫ η,q n η) := by rw [e,integral_add' r k]
    unfold X Y A at w
    rw [w]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [show ∀ b c x y : ℂ,(b-N₀ n*(c+(x+y)))-(b-N₀ n*(c+x))= -(N₀ n*y) from
      fun _ _ _ _ => by ring,norm_neg]
  exact ⟨step.mono fun _ h => h.1,limsupTransfer148
    (fun _ => by unfold reduced148Error; split <;> positivity)
    (fun _ => by unfold quarticSame148Error; split <;> positivity)
    z (step.mono fun _ h => h.2)⟩

include hl in
/-- R17 §3 applied to (119). Both mixed fourth cumulants have
vanished for each prescribed list before removing the list. -/
theorem r17_middle_quartic_same (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let A := F n (W n s) β (prescribedLists p ℓ α δ B j)
        IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n)) ∧
        Integrable (quarticSame148 (W n s) ν (ε n) (B*n) A)) ∧
      Tendsto (fun j => limsup
        (quarticSame148Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,i,v⟩ := r17_middle_no_double p a scale hd aspect g hg hl ha d hB
  have e (j) := removeMixed148 p a scale hd aspect g hg ha d hB β (prescribedLists p ℓ α δ B j)
    ((i j).mono fun _ h => ⟨h.choose,h.choose_spec.2⟩)
  refine ⟨β,inv,fun j => ?_,v.congr fun j => (e j).2⟩
  filter_upwards [i j,(e j).1] with n u w
  exact ⟨u.choose,u.choose_spec.1,w.choose_spec⟩

end
end SlabHeat3D.EulerSum
