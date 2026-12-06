import SlabHeat3D.Sep194Transfer
import SlabHeat3D.Sep194Seed
import SlabHeat3D.Sep194Marked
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
/-- R22 (194), separation on the actual normalized layer. The free leg
case keeps the differentiated index in the square sum. The two testing
matrices may change coordinates independently. The envelope is chosen
before the matrices, the requested accuracy and the slab size. -/
theorem separated194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ A P Q : ∀ n : ℕ,3*ε n<ν^4 → Matrix (Jₙ n) (Jₙ n) ℝ,
      Local194 A → Local194 P → Local194 Q →
      ∃ C : ℝ,0≤C ∧ ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      ∀ η : ℝ,∀ h : Fin (layerPred j+3),
        let K := K₀ n s β l η j
        let Y := leg194 (A n s) h K
        layerSize K≤b η ∧ layerSize Y≤C*b η ∧
        ∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
          ∀ (u v : Equiv.Perm (Iₙ n)) (i c : Bool),
          let read := fun X => cLength (test194 e (pick194 (P n s) i) (pick194 (Q n s) c) u v X)/
            Real.sqrt (slabVolume n (m n))
          read K≤t*b η ∧ read Y≤t*b η := by
  obtain ⟨b,ib,bp,seed⟩ := seed194 p a scale hd aspect g hg ha d hB β l j
  refine ⟨b,ib,bp,?_⟩
  intro A P Q ha hp hq
  obtain ⟨C,cp,hc⟩ := ha.1
  refine ⟨C,cp,?_⟩
  intro t ht
  let r := t/(C+1)
  have rp : 0<r := by unfold r; positivity
  have le : C*r≤t ∧ r≤t := by
    have z : r*(C+1)=t := div_mul_cancel₀ _ (by positivity)
    constructor <;> nlinarith only [z,cp,rp]
  filter_upwards [seed,hc,transfer194 p a hp hq rp,
    transfer194 p a (product194 hp ha) hq ht,transfer194 p a hp (product194 hq ha) ht]
    with n z bound both left right
  obtain ⟨s,w⟩ := z
  refine ⟨s,?_⟩
  intro η h
  let K := K₀ n s β l η j
  have size := (w η).1
  refine ⟨size,?_,?_⟩
  · have h₀ := coeff_of_square (x:=leg194 (A n s) h K) (y:=K)
      (norm_nonneg (A n s)) (leg_mass194 (A n s) h K)
    refine (div_le_div_of_nonneg_right h₀ (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul (bound s) size (layer_size_nonneg _) cp
  intro e u v i c
  have read := (w η).2 e
  have y := both s e K (b η) (bp η) size read u v i c
  refine ⟨y.trans (mul_le_mul_of_nonneg_right le.2 (bp η)),?_⟩
  dsimp only
  obtain ⟨q,rfl⟩ := e.surjective h
  cases q with
  | inl f =>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · rw [first194]
      exact left s e K (b η) (bp η) size read u v i c
    · rw [last194]
      exact right s e K (b η) (bp η) size read u v i c
  | inr f =>
    refine (div_le_div_of_nonneg_right (free194 _ _ _ _ _ _ _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul (bound s) y (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)) cp).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right le.1 (bp η)

end
end SlabHeat3D.EulerSum
