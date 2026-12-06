import SlabHeat3D.Sep194Split
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {k : ℕ}

local notation "L" => Fin k ⊕ Fin k
local notation "A₀" => leftLabels (Fin k) (Fin k)
local notation "Part" => Finpartition (Finset.univ : Finset L)

open Classical

def bond194 (i j : Fin k) : Finset L := {.inl i,.inr j}

private theorem inject194 (σ : Equiv.Perm (Fin k)) :
    Function.Injective (fun i => bond194 i (σ i)) := by
  intro i j h
  change bond194 i (σ i)=bond194 j (σ j) at h
  have t : Sum.inl i ∈ bond194 j (σ j) := h ▸ (by simp [bond194] : Sum.inl i ∈ bond194 i (σ i))
  simpa [bond194] using t

def matching194 (σ : Equiv.Perm (Fin k)) : Part :=
  Finpartition.ofExistsUnique (univ.image (fun i => bond194 i (σ i)))
    (fun _ _ => subset_univ _) (by
      intro x _
      cases x with
      | inl i =>
        refine ⟨bond194 i (σ i),⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,by simp [bond194]⟩,?_⟩
        rintro _ ⟨h,b⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        have : i=j := by simpa [bond194] using b
        rw [this]
      | inr j =>
        obtain ⟨i,rfl⟩ := σ.surjective j
        refine ⟨bond194 i (σ i),⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,by simp [bond194]⟩,?_⟩
        rintro _ ⟨h,b⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        have : i=j := σ.injective (by simpa [bond194] using b)
        rw [this]) (by simp [bond194])

private theorem belongs194 (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    bond194 i (σ i) ∈ (matching194 σ).parts :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem matches194 (σ : Equiv.Perm (Fin k)) :
    matching194 σ ∈ (crossingPartitions A₀ univ).filter
      (fun q => ∀ b ∈ q.parts,b.card=2) := by
  refine mem_filter.mpr ⟨mem_crossing.mpr ?_,?_⟩
  · intro b h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨⟨.inl i,by simp [bond194,leftLabels]⟩,⟨.inr (σ i),by simp [bond194,leftLabels]⟩⟩
  intro b h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [bond194]

theorem unique194 : Function.Injective (matching194 (k:=k)) := by
  intro σ τ h
  apply Equiv.ext; intro i
  have b := belongs194 σ i
  rw [h] at b
  have e := (matching194 τ).eq_of_mem_parts b (belongs194 τ i)
    (show Sum.inl i ∈ _ by simp [bond194]) (by simp [bond194])
  have y : Sum.inr (σ i) ∈ bond194 i (τ i) := by rw [←e]; simp [bond194]
  simpa [bond194] using y

theorem matching_product194 (σ : Equiv.Perm (Fin k)) (f : Finset L → ℝ) :
    ∏ b ∈ (matching194 σ).parts,f b=∏ i,f (bond194 i (σ i)) :=
  prod_image (inject194 σ).injOn

end
end SlabHeat3D.EulerSum
