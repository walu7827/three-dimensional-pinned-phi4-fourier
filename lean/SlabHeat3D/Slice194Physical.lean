import SlabHeat3D.Slice194Board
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

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- R22 (194), third bullet, on the original layer. This bound retains
the derivative index for both the equal-degree second remainder and
the first-order rectangular blocks to lower degrees. -/
theorem slice_multi194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (k : ℕ) (second : Bool) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let K := K₀ n s β l η j
        stack194 (fun i => layerSize (multi194 p (a n) s k second (headSlices K i)))≤
          power194 second (ε n)*(t*b η) := by
  obtain ⟨b,ib,bp,w⟩ := separated194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨G,_,hG⟩ := w _ _ _ (drift194 p a) (chart194 p a) (chart194 p a)
  refine ⟨b,ib,bp,?_⟩
  intro t ht
  let L := layerPred j+2
  let C := forwardCost ν 1
  have cp : 0≤C := zero_le_one.trans (forward_cost_one zero_le_one)
  obtain ⟨r,u,up,cut⟩ := cutoff194 (G:=C^L) (rate_pos194 p (k+L))
    (cost_pos194 (k:=k) (l:=L) p) (pow_nonneg cp (L-2)) ht
  filter_upwards [hG u up] with n hn
  obtain ⟨s,f⟩ := hn
  refine ⟨s,fun η => ?_⟩
  obtain ⟨sz,_,read⟩ := f η 0
  let K := K₀ n s β l η j
  have small : Reads194 (W n s) K (L-2+1) (u*b η) :=
    fun e z i c => (read e (Equiv.refl _) (shift192 n (m n) z) i c).1
  refine (slice_board194 p (a n) s k second r K (mul_nonneg up.le (bp η)) small).trans ?_
  exact mul_le_mul_of_nonneg_left
    (cut _ _ (bp η) (mul_le_mul_of_nonneg_left sz (pow_nonneg cp L))) (power_pos194 (a n) second)

end
end SlabHeat3D.EulerSum
