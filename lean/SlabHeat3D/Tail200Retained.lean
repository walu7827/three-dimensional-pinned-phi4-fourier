import SlabHeat3D.Tail200Total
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

/-- R22 §6 before (194)–(198). The initial difference of Appell and
orthogonal reads and the signed terms through paper layer L are intact. -/
def retained200 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (L n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    retainedRead p zero_le_one (a n) s (η/n) (B*n) (growingWindows B n)
      (fun _ => 1) (halfSlots (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)) (L-1)
  else 0

local notation "A" => source190 (m:=m) p a g α δ B
local notation "P" => retained200 (m:=m) p a g α δ B

include scale hd aspect hg hl in
theorem retained200_small (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B)))
    {r : ℝ} (hr : 0<r) :
    ∀ᶠ L in atTop,∀ᶠ n in atTop,
      Integrable (A β l n) ∧ Integrable (P β l L n) ∧
      ‖∫ η,A β l n η-P β l L n η‖<r := by
  obtain ⟨k,t⟩ := eventually_atTop.1 (total200 p a scale hd aspect g hg hl ha d hB β inv l r hr)
  filter_upwards [eventually_ge_atTop (k+1)] with L hL
  filter_upwards [t (L-1) (by omega),fourth_boards p a scale,
    source190_exact (m:=m) p a scale g hl ha d hB β inv l] with n h b i
  have z : Integrable (fun η => A β l n η-P β l L n η) ∧
      ‖∫ η,A β l n η-P β l L n η‖<r := by
    simp only [source190,retained200,dif_pos b.1]
    exact h b.1
  refine ⟨i.1,?_,z.2⟩
  exact (i.1.sub z.1).congr (ae_of_all _ fun η => by simp)

end
end SlabHeat3D.EulerSum
