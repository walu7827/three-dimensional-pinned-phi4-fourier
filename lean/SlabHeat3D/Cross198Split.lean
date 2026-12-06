import SlabHeat3D.Matrix197Decay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin l)

/-- Delete the marked block and sum independently over its labels in
each slot. The two slots in R22 (198) have different degrees. -/
theorem split198 (f g : Finset (Fin k ⊕ Fin l) → ℝ) :
    (∑ p ∈ crossingPartitions A univ,∑ b ∈ p.parts,(∏ q ∈ p.parts.erase b,f q)*g b)=
      ∑ s : Finset (Fin k),∑ t : Finset (Fin l),if s.Nonempty ∧ t.Nonempty then
        (∑ p ∈ crossingPartitions A (univ\s.disjSum t),∏ q ∈ p.parts,f q)*g (s.disjSum t)
      else 0 := by
  rw [marked_crossing_sum,powerset_univ]
  let e : Finset (Fin k) × Finset (Fin l) ≃ Finset (Fin k ⊕ Fin l) :=
    ⟨fun u => u.1.disjSum u.2,fun b => (b.toLeft,b.toRight),
      by intro u; simp,fun _ => toLeft_disjSum_toRight⟩
  let h := fun b => if (b ∩ A).Nonempty ∧ (b\A).Nonempty then
    (∑ p ∈ crossingPartitions A (univ\b),∏ q ∈ p.parts,f q)*g b else 0
  have z : (∑ b ∈ univ.erase ∅,h b)=∑ b,h b := by
    rw [←sum_erase_add univ h (mem_univ ∅)]
    simp [h]
  rw [z,←e.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have a : s.disjSum t ∩ A=s.map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext i; cases i <;> simp [leftLabels]
  have b : s.disjSum t\A=t.map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext i; cases i <;> simp [leftLabels]
  change h (s.disjSum t)=_
  simp [h,a,b]

theorem outside198 (a : Fin k → J) (d : Fin l → J) (s : Finset (Fin k)) (t : Finset (Fin l)) :
    (∑ q ∈ crossingPartitions A (univ\s.disjSum t),
      ∏ b ∈ q.parts,jointCumulant ρ (Y ∘ Sum.elim a d) b)=
      energyAppellGram U ρ (a ∘ outsideLegs s) (d ∘ outsideLegs t) := by
  letI := harmonic_probability (n:=n) (M:=M) p hg he hs
  let z := Sum.elim a d
  have h := (appell_gram_expansion ρ (Y ∘ z) (harmonic_label_integrable p hg he hs z)
    A (univ\s.disjSum t)).2
  rw [show (univ\s.disjSum t) ∩ A=sᶜ.map ⟨Sum.inl,Sum.inl_injective⟩ by
        ext i; cases i <;> simp [leftLabels],
      show (univ\s.disjSum t)\A=tᶜ.map ⟨Sum.inr,Sum.inr_injective⟩ by
        ext i; cases i <;> simp [leftLabels]] at h
  have e {r : ℕ} (u : Finset (Fin r)) (F : Fin r → Ph → ℝ) (x : Ph) :
      appellCoefficient ρ F uᶜ x=appellCoefficient ρ (F ∘ outsideLegs u) univ x := by
    rw [←outside_legs_map,appell_map]
  simp_rw [appell_map,e] at h
  exact h.symm

end
end SlabHeat3D.EulerSum
