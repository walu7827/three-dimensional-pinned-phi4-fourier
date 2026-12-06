import SlabHeat3D.Local203Pair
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
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

variable (hl : 0<ℓ)

include scale hd aspect hg hl in
/-- R23 (203) in the fixed-layer pairing used in (210). The error
is integrable for all sufficiently large boards and its signed integral
vanishes. No approximation is made in the true source or inside Y_l. -/
theorem r23_203 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Fades128 (fun n η => if s : 3*ε n<ν^4 then
      paired203 p (a n) s B η (x₀ n s β l η) j else 0) := by
  have hb := d.le.trans hB
  obtain ⟨e,b,i,t,h⟩ := layer_error203 p a scale hd aspect g hg hl ha d hB β l j
  obtain ⟨H,hp,v⟩ := board190_scale a scale
  let k := layerPred j+2
  let A := H^(j+1)*readCost196 B (layerPred j+3)
  have ap : 0≤A := by
    have := zero_le_one.trans hp
    unfold A readCost196
    positivity
  apply integrate199 (e:=fun n η => A*e n η) _ _ (i.const_mul A)
  · filter_upwards [h,v,fourth_boards p a scale,small199 (ν:=ν) a scale k] with n u w q sm
    obtain ⟨s,r⟩ := u
    intro η
    rw [dif_pos s]
    exact ⟨(paired_bound203 p (a n) s q.2 hb η _ j (sm k (by simp)) w).trans
      (mul_le_mul_of_nonneg_left (r η).1 ap),mul_le_mul_of_nonneg_left (r η).2 ap⟩
  · filter_upwards [fourth_boards p a scale] with n q
    obtain ⟨s,hn⟩ := q
    simp only [dif_pos s]
    exact paired_integrable203 p (a n) s hn hb (fun η => x₀ n s β l η)
      (input199 p a g hl ha d hB β inv l s hn) j
  · intro η
    simpa only [mul_zero] using (t η).const_mul A

end
end SlabHeat3D.EulerSum
