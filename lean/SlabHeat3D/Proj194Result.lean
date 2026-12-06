import SlabHeat3D.Proj194Return
import SlabHeat3D.Sep194Gram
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
/-- R22 (194), substitution into the left Gram equation. This retains
the actual Gram on both drift terms. The sliced expression here still
contains only pair blocks and the displayed undifferentiated first term. -/
theorem physical_return194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let V := W n s
      let μ := gibbs n (m n) ν 1 (ε n)
      let T := symmetricTensors (Jₙ n) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (E : T ≃ₗ[ℂ] T) (Q : T →ₗ[ℂ] T),
        DiagonalGradeEstimate V ν 1 (ε n) (radius195 ν 1 (layerPred j)) O E Q ∧
        ∀ η : ℝ,let K := K₀ n s β l η j
        ∃ Y Z : T,Y.val=harmonicAction V K ∧ Z.val=selectedDrift V V⁻¹ K ∧
          layerSize Z.val≤t*b η ∧
          layerSize ((3*(ε n:ℂ)) • ((E Z).val-Z.val))≤ε n^2*(t*b η) ∧
          layerSize ((∑ h,slicedPair194 V μ h K)+((-3:ℂ)*ε n) • allPairs V⁻¹ Y.val-
            (E Y).val-(ε n:ℂ)^2 • massShift194 (star194 V ν (ε n)) V K)≤ε n^2*(t*b η) := by
  obtain ⟨b,ib,bp,hb⟩ := physical_projection194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨c,ic,cp,hc⟩ := physical_multi194 p a scale hd aspect g hg ha d hB β l j
    (layerPred j+3) true
  obtain ⟨f,ifr,fp,hf⟩ := physical_pair194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨w,iw,wp,hw⟩ := gram_product194 p a scale hd aspect g hg ha d hB β l j
  let k := layerPred j+3
  let u := fun η => f η+(k:ℝ)*c η+b η
  have iu : Integrable u := (ifr.add (ic.const_mul _)).add ib
  have up (η) : 0≤u η := add_nonneg
    (add_nonneg (fp η) (mul_nonneg (by positivity) (cp η))) (bp η)
  refine ⟨fun η => w η+u η,iw.add iu,fun η => add_nonneg (wp η) (up η),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n^2≤t := by
    apply ((coupling198 a scale).pow 2).eventually_le_const
    simpa using ht
  filter_upwards [hw t ht,hb t ht,hc t ht,hf,small] with n sel proj multi pair sm
  obtain ⟨s,O,E,Q,diag,read⟩ := sel
  obtain ⟨_,v⟩ := proj
  obtain ⟨_,r⟩ := multi
  obtain ⟨_,q⟩ := pair
  refine ⟨s,O,E,Q,diag,fun η => ?_⟩
  let V := W n s
  let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
  let Y : symmetricTensors (Jₙ n) k :=
    ⟨harmonicAction V K.val,harmonic_action_symmetric V K.property⟩
  obtain ⟨Z,eq,z,z'⟩ := read η
  have inc := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (up η) : w η≤w η+u η) ht.le
  refine ⟨Y,Z,rfl,eq,z.trans inc,z'.trans (mul_le_mul_of_nonneg_left inc (sq_nonneg _)),?_⟩
  have corr := (v η Y (Or.inr rfl)).2 _ _ _ _ diag
  refine (return_bound194 p (a n) s K.val K.property (E Y).val).trans
    ((add_le_add (add_le_add (q η).2 (sum_le_sum (fun i _ => (r η i).2))) corr).trans ?_)
  simp only [power194,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm (fp η)) (sq_nonneg (ε n))
  have z₀ := mul_nonneg (sq_nonneg (ε n)) (mul_nonneg ht.le (wp η))
  unfold u k
  linarith only [e,z₀]

end
end SlabHeat3D.EulerSum
