import SlabHeat3D.M4GrFourierMain
import SlabHeat3D.M4RecConcrete

/-!
# M4: the sizes of the le:gr-fourier family feed le:gr-coarse

growing.tex: "Let `H=T^{C_0}≥max|τ_ν|`" and define `𝒫_j` (eq:gr-P) with the family of
le:gr-fourier, `#+∑|a|+max(|τ|+|z|)≤T^{C_0}`. `gr_fourier_sizes` extracts the two conditions
used by `rec_slab_concrete` (`∑|a|≤T^{C_0}`, `|τ_ν|≤T^{C_0}`) with `C_0≥0`.
-/

namespace SlabHeat3D
open SlabHeat3D.EulerSum

theorem gr_fourier_sizes {ν : ℝ} (p : 0<ν) : ∃ C0 : ℝ,0 ≤ C0 ∧ ∀ T : ℝ,2 ≤ T →
    ∃ (ι : Type) (_ : Fintype ι) (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
    (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) ∧
    ∑ i,|a i| ≤ T^C0 ∧ (∀ i,|τ i| ≤ T^C0) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) := by
  obtain ⟨C0,h⟩ := gr_fourier p
  refine ⟨max C0 0,le_max_right _ _,fun T hT => ?_⟩
  obtain ⟨ι,_,a,τ,z,happ,hsz,r1,r2⟩ := h T hT
  have T1 : (1:ℝ) ≤ T := by linarith
  have up : T^C0 ≤ T^(max C0 0) := Real.rpow_le_rpow_of_exponent_le T1 (le_max_left _ _)
  have pos : (0:ℝ) < T^(max C0 0) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨ι,inferInstance,a,τ,z,happ,?_,fun i => ?_,r1,r2⟩
  · by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      have := hsz i
      have c0 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      have : (0:ℝ) ≤ abs (τ i)+abs ((z i).1:ℝ)+abs ((z i).2:ℝ) := by positivity
      linarith
    · rw [not_nonempty_iff] at hι
      simp only [Finset.univ_eq_empty,Finset.sum_empty]; exact pos.le
  · have := hsz i
    have c0 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have : (0:ℝ) ≤ ∑ j,abs (a j) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : (0:ℝ) ≤ abs ((z i).1:ℝ)+abs ((z i).2:ℝ) := by positivity
    linarith

end SlabHeat3D
