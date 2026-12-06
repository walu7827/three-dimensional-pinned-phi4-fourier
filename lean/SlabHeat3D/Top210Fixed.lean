import SlabHeat3D.Top210Sum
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

/-- W_L against the true source, with the original combined test. -/
def response210 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (L n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    paper210 p (a n) s B L η (halfSlots (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l))
  else 0

def top210 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (i n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    omitted210 p (a n) s B η (halfSlots (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)) i
  else 0

include scale hd aspect hg hl in
theorem fixed210 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (i : ℕ) :
    Fades128 (fun n η => response199 (m:=m) p a g α δ B β l (i+2) n η-
      response210 (m:=m) p a g α δ B β l (i+1) n η-top210 (m:=m) p a g α δ B β l i n η) := by
  let f := fun j n η => if s : 3*ε n<ν^4 then
    retained207 p (a n) s B η (x₀ n s β l η) j else 0
  have h (L : ℕ) : Fades128 (fun n η => ∑ j ∈ range L,f j n η) := by
    induction L with
    | zero => simp [Fades128,integrable_zero]
    | succ L ih =>
      simp only [sum_range_succ]
      exact ih.add (retained_fades207 p a scale hd aspect g hg hl ha d hB β inv l L)
  apply (h (i+1)).congr
  filter_upwards [fourth_boards p a scale] with n q η
  obtain ⟨s,hn⟩ := q
  simp only [response199,response210,top210,f,dif_pos s,
    telescope210 p (a n) s B hn (d.le.trans hB),add_sub_cancel_right]

end
end SlabHeat3D.EulerSum
