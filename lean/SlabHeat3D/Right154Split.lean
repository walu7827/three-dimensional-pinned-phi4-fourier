import SlabHeat3D.Force152Middle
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

def lower154 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    lower148 (W n s) ν (ε n) (B*n)
      (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B · β l) η
  else 0

def same154 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    sameOnly148 (W n s) ν (ε n) (B*n)
      (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B · β l) η
  else 0

theorem Fades128.sub {f g : ℕ → ℝ → ℂ} (u : Fades128 f) (v : Fades128 g) :
    Fades128 (fun n η => f n η-g n η) := by
  have t := u.2.sub v.2
  rw [sub_zero] at t
  exact ⟨(u.1.and v.1).mono fun _ h => h.1.sub h.2,
    t.congr' ((u.1.and v.1).mono fun _ h => (integral_sub h.1 h.2).symm)⟩

include scale hd aspect hg in
/-- Sum the previously estimated contractions with their original signs
before taking the absolute value of the frequency integral in (154). -/
theorem right154_split (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    Fades128 (fun n η => lower154 (m:=m) p a g α δ B β l n η-
      same154 (m:=m) p a g α δ B β l n η) := by
  have hb := d.trans_le hB
  have t : ∀ᶠ n : ℕ in atTop,0≤B*n := Eventually.of_forall fun n => by positivity
  have x := r17_double_total (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
    t hd aspect g hg ha d hB β l
  have y (r : ℕ) (hr : r=2 ∨ r=3) :=
    r17_mixed_total (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
      t hd aspect g hg hr ha d hB β l
  have u := quarticTotal148 p a scale hd aspect g hg
    (weightedLeft148 (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
      t hd aspect hb) ha d hB β l
  have v := quarticTotal148 p a scale hd aspect g hg
    (weightedCross148 (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
      t hd aspect hb) ha d hB β l
  have w := r17_inner_total (m:=m) (L:=fun _ => 0) p a scale (fun _ => le_rfl)
    t hd aspect g hg ha d hB β l
  apply (x.add (((y 2 (.inl rfl)).add (y 3 (.inr rfl))).add (u.add (v.add w)))).congr
  filter_upwards [fourth_boards p a scale,t] with n h ht
  obtain ⟨s,hn⟩ := h
  intro η
  let A := F n (W n s) β l
  have e : remaining148 (W n s) ν (ε n) (B*n) A η=
      quarticSame148 (W n s) ν (ε n) (B*n) A η+
      (mixedRead148 2 (W n s) ν (ε n) 0 (B*n) (η/n) (A η)+
       mixedRead148 3 (W n s) ν (ε n) 0 (B*n) (η/n) (A η)) := by
    simp only [remaining148,quarticSame148,mixedRead148,add_assoc]
  have r := lowerDouble148 p (a n) s hn ht A η
    (total148_sign p (a n) s _ _ _ _ η β l)
  rw [e,splitQuartic148 p (a n) s hn ht] at r
  simp only [lower154,same154,boardDouble148,boardMixed148,boardQuartic148,dif_pos s]
  rw [r]
  unfold crossSame148 sameOnly148
  dsimp only [A]
  ring

end
end SlabHeat3D.EulerSum
