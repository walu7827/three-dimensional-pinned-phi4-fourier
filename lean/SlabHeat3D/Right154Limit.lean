import SlabHeat3D.Right154Split
import SlabHeat3D.Low152Limit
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

include scale hd aspect hg hl
theorem right154_difference (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (fun n η => lower154 (m:=m) p a g α δ B β l n η-
      boardLow152 (m:=m) p a g α δ B β l n η) := by
  let z := fun n η => if s : 3*ε n<ν^4 then
      end152 p (a n) s (fun x => Matrix.of (F n (W n s) β l x)) (B*n) η
    else 0
  have t : ∀ᶠ n in atTop,Integrable (z n) ∧ (∫ η,z n η)=0 := by
    filter_upwards [fourth_boards p a scale] with n h
    obtain ⟨s,hn⟩ := h
    simp only [z,dif_pos s]
    exact r17_end152 p (a n) s hn hl (mul_nonneg ha.le (sq_nonneg _)) d hB _ β inv l
  have e : Fades128 z :=
    ⟨t.mono fun _ h => h.1,tendsto_const_nhds.congr' (t.mono fun _ h => h.2.symm)⟩
  have q := r17_initial152 p a scale hd aspect g hg hl ha d hB β inv l
  have x := weightedTotal152 (m:=m) p a scale (weightedError152 p a scale hl (d.trans_le hB))
    hd aspect g hg ha d hB β l
  have y := weightedTotal152 (m:=m) p a scale
    (weightedHigh152 p a scale hl hd aspect (d.trans_le hB)) hd aspect g hg ha d hB β l
  have r := right154_split (m:=m) p a scale hd aspect g hg ha d hB β l
  apply (r.add ((e.sub q).add (x.sub y))).congr
  filter_upwards [fourth_boards p a scale,positive152 a scale hl] with n h hp
  obtain ⟨s,hn⟩ := h
  intro η
  have ht := mul_nonneg (d.le.trans hB) (Nat.cast_nonneg n)
  simp only [same154,z,boardInitial152,boardRead152,boardLow152,dif_pos s,
    errorFamily152,highFamily152]
  rw [endpoint152_balance p (a n) s hp hn ht,interior152_split p (a n) s hn ht]
  unfold lowRead152 lowValue152
  ring

/-- R17 (154) on the original combined input. The only integrability
premise comes from the exact time and frequency exchange in (148). -/
theorem right154_limit (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,Integrable (lower154 (m:=m) p a g α δ B β l n)) :
    Fades128 (lower154 (m:=m) p a g α δ B β l) := by
  have r := right154_difference p a scale hd aspect g hg hl ha d hB β inv l
  have j : ∀ᶠ n in atTop,Integrable (boardLow152 (m:=m) p a g α δ B β l n) := by
    filter_upwards [i,r.1] with n h k
    simpa only [Pi.sub_def,sub_sub_cancel] using h.sub k
  apply (r.add (low152_limit p a scale hd aspect g hg hl ha d hB β l j)).congr
  exact Eventually.of_forall fun _ _ => sub_add_cancel _ _

end
end SlabHeat3D.EulerSum
