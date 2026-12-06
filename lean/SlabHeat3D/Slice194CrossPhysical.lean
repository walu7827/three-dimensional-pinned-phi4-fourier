import SlabHeat3D.Slice194Small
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
/-- Both gradient cross terms and the product of the two low
corrections are absorbed uniformly over the symmetric testing slot. -/
theorem physical_cross194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        let O := physicalGrade (k:=layerPred j+2) p zero_le_one (a n) V
        let A := fun X i => energyAppellTensor V μ (headSlices (k:=layerPred j+2) X i)
        ∀ H : symmetricTensors (Jₙ n) (layerPred j+3),
          ‖(∫ x,conj (O H.val x)*equilibriumAction ν 1 (ε n) (O K) x ∂μ)-
            ((layerPred j+3:ℕ):ℂ)^2*slicePair V μ (A H.val) (A K)‖/slabVolume n (m n)≤
            ε n^2*(t*b η)*layerSize H.val := by
  obtain ⟨b,ib,bp,u⟩ := physical_projection194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨c,ic,cp,v⟩ := physical_slice_projection194 p a scale hd aspect g hg ha d hB β l j
  let L := layerPred j+1
  let C := crossCost194 ν L
  have pos := cross_cost_pos194 ν L
  refine ⟨fun η => C*(b η+c η),(ib.add ic).const_mul _,
    fun η => mul_nonneg pos (add_nonneg (bp η) (cp η)),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n*Real.exp (2*gradeExponent ν 1*
      (((L+1+1:ℕ):ℝ)+1)^4)≤1/10 := by
    apply ((coupling198 a scale).mul_const _).eventually_le_const
    rw [zero_mul]; norm_num
  filter_upwards [small,u t ht,v t ht] with n sm w z
  obtain ⟨s,proj⟩ := w
  obtain ⟨_,slice⟩ := z
  refine ⟨s,fun η H => ?_⟩
  let K := slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j
  refine (small_cross194 p (a n) s sm H.property K.property
    (mul_nonneg ht.le (bp η)) (mul_nonneg ht.le (cp η))
    ((proj η K (Or.inl rfl)).1) (slice η).2).trans_eq ?_
  change ε n^2*(C*(t*b η+t*c η))*layerSize H.val=_
  ring

end
end SlabHeat3D.EulerSum
