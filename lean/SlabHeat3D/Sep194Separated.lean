import SlabHeat3D.Sep194Physical
import SlabHeat3D.Sep194Offset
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

/-- In the energy basis take both testing matrices in separated194
to be the identity. -/
theorem identity194 : Local194 (m:=m) (ν:=ν) (ε:=ε) (fun _ _ => 1) := by
  constructor
  · refine ⟨1,zero_le_one,Eventually.of_forall fun n _ => op192 zero_le_one ?_⟩
    intro x
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,
      ↓reduceIte,one_pow,le_refl]
  intro t ht
  refine ⟨0,Eventually.of_forall fun n _ => ⟨1,?_,by simpa using ht.le⟩⟩
  intro i j far
  have ne : i≠j := by rintro rfl; simp [slab_steps_self] at far
  exact Matrix.one_apply_ne ne

include scale hd aspect hg in
/-- Physical position and momentum readings with the actual signed
normal displacement. A single estimate holds for every choice of leg,
including a derivative index left free in the square sum. -/
theorem offsets194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (A : ∀ n : ℕ,3*ε n<ν^4 → Matrix (Jₙ n) (Jₙ n) ℝ) (ha₀ : Local194 A) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ h : Fin (layerPred j+3),∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
      ∀ z : RelativeStep,∀ c : Fin 2 → Bool,
        let K := K₀ n s β l η j
        let read := fun X => cLength (offset193 z (W n s) 0 e c X)/
          Real.sqrt (slabVolume n (m n))
        read K≤t*b η ∧ read (leg194 (A n s) h K)≤t*b η := by
  obtain ⟨b,ib,bp,r⟩ := separated194 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨_,_,v⟩ := r A _ _ ha₀ (inverse194 p a) (inverse194 p a)
  refine ⟨b,ib,bp,?_⟩
  intro t ht
  filter_upwards [v t ht] with n y
  obtain ⟨s,h⟩ := y
  refine ⟨s,?_⟩
  intro η i e z c
  have q := (h η i).2.2 e
  exact ⟨displaced194 _ e _ (fun u v b f => (q u v b f).1) z c,
    displaced194 _ e _ (fun u v b f => (q u v b f).2) z c⟩

end
end SlabHeat3D.EulerSum
