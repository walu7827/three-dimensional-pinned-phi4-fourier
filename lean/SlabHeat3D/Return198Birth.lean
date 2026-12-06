import SlabHeat3D.Return198Old
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {k : ℕ}

/-- The last sentence of R22 §2 uses the estimate before the time
integral. With two old marks the three fresh rows are all free. -/
theorem birth_pair198 {δ : ℝ} (hd : 0<δ) :
    ∃ K : ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      {k : ℕ} (e : MarkLayout (k+3) (k+1)),(∃ r : Fin 2,3≤(e (.inl r)).val) →
      ∀ (sh : Fin 2 → Equiv.Perm (Site n M)) (c : Fin 2 → Bool)
        (X : ComplexSlots (SlabCoord (Site n M)) (k+1)) (H : ℝ),0≤H →
        let B := hartreeEnergyRoot n M p zero_le_one a s
        (∀ d (g : MarkLayout (k+1) d) u b,size193 u B 0 g b X≤H) →
        size193 sh B 0 e c (rawRise B⁻¹ X)≤K*H+δ*layerSize X := by
  obtain ⟨K,_,bound⟩ := reduce192 p (t:=0) le_rfl hd
  refine ⟨max K (readingScale ν^3),?_⟩
  intro n M _ ε a s k e old sh c X H hp B prev
  by_cases hit : touchesNew e
  · obtain ⟨r,hr⟩ := hit
    obtain ⟨q,hq⟩ := old
    have ne : q≠r := by rintro rfl; exact (not_lt_of_ge hq) hr
    have eq : r.succAbove 0=q := by fin_cases r <;> fin_cases q <;> first | rfl | exact (ne rfl).elim
    have h := bound n M a s e ⟨r,hr,by rw [eq]; exact hq⟩ sh c X H hp prev
    rw [propagate_zero] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) le_rfl)
  obtain ⟨g,hg⟩ := old_birth198 p a s sh e hit c X
  exact hg.trans ((mul_le_mul (le_max_right _ _) (prev _ g sh c)
    (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))
    ((pow_nonneg (reading_scale_pos ν).le _).trans (le_max_right _ _))).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (layer_size_nonneg _))))

end
end SlabHeat3D.EulerSum
