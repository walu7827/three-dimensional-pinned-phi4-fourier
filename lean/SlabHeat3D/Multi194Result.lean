import SlabHeat3D.Multi194Pure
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
/-- R22 (194), first bullet. The actual normalized pure Appell Gram
on the prescribed layer, through second order before projection. -/
theorem pure194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        layerSize (act194 (normalizedGram V μ (k:=layerPred j+3)) K-K-
          ((-3:ℂ)*ε n) • allPairs V⁻¹ K-
          (ε n:ℂ)^2 • (∑ h,leg194 (star194 V ν (ε n)) h K))≤ε n^2*(t*b η) := by
  obtain ⟨b,ib,bp,pairs⟩ := physical_pair194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨c,ic,cp,multi⟩ := physical_multi194 p a scale hd aspect g hg ha d hB β l j
    (layerPred j+3) true
  refine ⟨fun η => b η+c η,ib.add ic,fun η => add_nonneg (bp η) (cp η),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n^2≤t := by
    apply ((coupling198 a scale).pow 2).eventually_le_const
    simpa using ht
  filter_upwards [pairs,multi t ht,small] with n h w sm
  obtain ⟨s,r⟩ := h
  obtain ⟨_,u⟩ := w
  refine ⟨s,fun η => ?_⟩
  let K := slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j
  refine (pure_bound194 p (a n) s K.property).trans
    ((add_le_add (r η).1 (u η 0).1).trans ?_)
  change ε n^4*b η+ε n^2*(t*c η)≤ε n^2*(t*(b η+c η))
  rw [mul_add t,mul_add (ε n^2)]
  apply add_le_add_left
  rw [show ε n^4=ε n^2*ε n^2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm (bp η)) (sq_nonneg _)

include scale hd aspect hg in
/-- R22 (194), second bullet before solving the lower Gram equations.
For every lower degree this is the full rectangular Appell matrix. -/
theorem lower194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (k : ℕ) (lt : k<layerPred j+3) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ h : Fin (layerPred j+3),
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        let G := energyAppellGram V μ (k:=k) (l:=layerPred j+3)
        layerSize (act194 G K)≤ε n*(t*b η) ∧
        layerSize (act194 G (driftLeg V h K))≤ε n*(t*b η) := by
  have q := physical_multi194 p a scale hd aspect g hg ha d hB β l j k false
  simp only [lower_action194 _ _ _ lt,power194,Bool.false_eq_true,if_false] at q
  exact q

end
end SlabHeat3D.EulerSum
