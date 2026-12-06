import SlabHeat3D.Multi194Board
import SlabHeat3D.Multi194Limit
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

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- The multipoint sum in physical coordinates, with both chart changes.
Use second=true for equal degrees and false for lower output. The same
envelope works after any one of the actual transposed drift actions. -/
theorem physical_multi194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (k : ℕ) (second : Bool) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      ∀ η : ℝ,∀ h : Fin (layerPred j+3),
        let K := K₀ n s β l η j
        let err := fun X => layerSize (multi194 p (a n) s k second (n:=n) (M:=m n)
          (l:=layerPred j+3) X)
        err K≤power194 second (ε n)*(t*b η) ∧
        err (driftLeg (W n s) h K)≤power194 second (ε n)*(t*b η) := by
  obtain ⟨b,ib,bp,w⟩ := separated194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨G,gp,hG⟩ := w _ _ _ (drift194 p a) (chart194 p a) (chart194 p a)
  refine ⟨b,ib,bp,?_⟩
  intro t ht
  let L := layerPred j+3
  let C := forwardCost ν 1
  have cp : 0≤C := zero_le_one.trans (forward_cost_one zero_le_one)
  obtain ⟨r,u,up,cut⟩ := cutoff194 (G:=C^L*(1+G)) (rate_pos194 p (k+L))
    (cost_pos194 (k:=k) (l:=L) p) (pow_nonneg cp (L-2)) ht
  filter_upwards [hG u up] with n hn
  obtain ⟨s,f⟩ := hn
  refine ⟨s,?_⟩
  intro η h
  let K := K₀ n s β l η j
  let V := W n s
  obtain ⟨x,y,read⟩ := f η h
  have applyBound (X : ComplexSlots (Jₙ n) L) (size : layerSize X≤(1+G)*b η)
      (small : Reads194 V X (L-2) (u*b η)) :
      layerSize (multi194 p (a n) s k second X)≤power194 second (ε n)*(t*b η) := by
    refine (board194 p (a n) s k second r X (mul_nonneg up.le (bp η)) small).trans ?_
    apply mul_le_mul_of_nonneg_left _ (power_pos194 (a n) second)
    exact cut _ _ (bp η) ((mul_le_mul_of_nonneg_left size (pow_nonneg cp L)).trans_eq
      (mul_assoc _ _ _).symm)
  constructor
  · apply applyBound K (x.trans (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (mul_nonneg gp (bp η))))
    exact fun e z i c => (read e (Equiv.refl _) (shift192 n (m n) z) i c).1
  apply applyBound (driftLeg V h K) (y.trans (by rw [add_mul,one_mul]; exact le_add_of_nonneg_left (bp η)))
  exact fun e z i c => (read e (Equiv.refl _) (shift192 n (m n) z) i c).2

end
end SlabHeat3D.EulerSum
