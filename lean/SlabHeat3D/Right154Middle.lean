import SlabHeat3D.Right154Limit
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

/-- The original (119) error after the signed integral (154) is
removed. The surviving time density still uses the true source. -/
def right154Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    let V := W n s
    let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
      prescribedBathGap p ℓ α δ B-N₀ n*(∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)‖
  else 0

include scale hd aspect hg hl in
/-- R17 (154) and its substitution in (119), for every prescribed
list before removing the list cut. The frequency weights are already
in the input. No harmonic source replacement is made here. -/
theorem r17_middle_154 (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,Fades128 (lower154 (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j))) ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let A := F n (W n s) β (prescribedLists p ℓ α δ B j)
        IntegrableOn (time148 p (a n) s (B*n) A) (Icc 0 (B*n))) ∧
      Tendsto (fun j => limsup
        (right154Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,i,v⟩ := r17_middle_expansion p a scale hd aspect hl g hg ha d hB
  have r (j) : Fades128 (lower154 (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) := by
    apply right154_limit p a scale hd aspect g hg hl ha d hB β inv
    filter_upwards [i j] with n h
    obtain ⟨s,_,k⟩ := h
    have eq : lower154 (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j) n=
        lower148 (W n s) ν (ε n) (B*n) (F n (W n s) β (prescribedLists p ℓ α δ B j)) :=
      funext fun _ => dif_pos s
    rw [eq]
    exact k
  refine ⟨β,inv,r,fun j => (i j).mono fun _ h => ⟨h.choose,h.choose_spec.1⟩,v.congr fun j => ?_⟩
  have z := ((prefactor128 a scale).mul (r j).2).norm
  rw [mul_zero,norm_zero] at z
  refine limsupTransfer148 (fun _ => by unfold middle148Error; split <;> positivity)
    (fun _ => by unfold right154Error; split <;> positivity) z ?_
  filter_upwards [fourth_boards p a scale] with n h
  simp only [middle148Error,right154Error,lower154,dif_pos h.1]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [show ∀ b c x : ℂ,(b-N₀ n*(c+x))-(b-N₀ n*c)= -(N₀ n*x) from
    fun _ _ _ => by ring,norm_neg]

end
end SlabHeat3D.EulerSum
