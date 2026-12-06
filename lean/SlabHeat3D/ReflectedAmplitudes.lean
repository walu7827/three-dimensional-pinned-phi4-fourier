import SlabHeat3D.ReflectedTransfer
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

def reflectionA (ρ : ℂ) (u : ℕ → ℂ) (s : ℕ) := ρ^s*(u (s+1)-ρ*u s)
def reflectionB (ρ : ℂ) (u : ℕ → ℂ) (s : ℕ) := (ρ⁻¹)^s*(ρ*u s-ρ^2*u (s+1))

theorem transfer_amplitude_steps (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) (s : ℕ) :
    let u := leftTransfer a b
    let v := a s-(ρ+ρ⁻¹)
    reflectionA ρ u (s+1)=reflectionA ρ u s+v*u (s+1)*ρ^(s+1) ∧
    reflectionB ρ u (s+1)=reflectionB ρ u s-v*u (s+1)*ρ*(ρ⁻¹)^s := by
  intro u v
  have step : u (s+2)=a s*u (s+1)-u s := leftTransfer.eq_3 ..
  constructor
  · unfold reflectionA; rw [step,pow_succ]; dsimp only [v]; field_simp; ring
  · unfold reflectionB; rw [step,pow_succ]; dsimp only [v]; field_simp; ring

/-- Equation (30), with finite, unfrozen potentials and no infinite expansion. -/
theorem finite_reflection_amplitudes (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) (i : ℕ) :
    let u := leftTransfer a b
    let v := fun s => a s-(ρ+ρ⁻¹)
    reflectionA ρ u i=1-b*ρ+∑ s ∈ range i,v s*u (s+1)*ρ^(s+1) ∧
    reflectionB ρ u i=b*ρ-ρ^2-∑ s ∈ range i,v s*u (s+1)*ρ*(ρ⁻¹)^s := by
  intro u v
  induction i with
  | zero => simp [reflectionA,reflectionB,u,leftTransfer,mul_comm]
  | succ i ih =>
    have step := transfer_amplitude_steps a b ρ hρ i
    change reflectionA ρ u (i+1)=reflectionA ρ u i+v i*u (i+1)*ρ^(i+1) ∧
      reflectionB ρ u (i+1)=reflectionB ρ u i-v i*u (i+1)*ρ*(ρ⁻¹)^i at step
    rw [step.1,step.2,ih.1,ih.2,Finset.sum_range_succ,Finset.sum_range_succ]; constructor <;> ring

theorem two_wave_transfer_identity (ρ : ℂ) (hρ : ρ≠0) (u : ℕ → ℂ) (s : ℕ) :
    (1-ρ^2)*u (s+1)=reflectionA ρ u s*(ρ⁻¹)^s+reflectionB ρ u s*ρ^s := by
  have h : ρ^s*(ρ⁻¹)^s=1 := by rw [←mul_pow,mul_inv_cancel₀ hρ,one_pow]
  unfold reflectionA reflectionB
  linear_combination (-(u (s+1)-ρ*u s)-(ρ*u s-ρ^2*u (s+1)))*h

theorem two_wave_transfer (ρ : ℂ) (hρ : ρ≠0) (band : 1-ρ^2≠0) (u : ℕ → ℂ) (s : ℕ) :
    u (s+1)=(reflectionA ρ u s*(ρ⁻¹)^s+reflectionB ρ u s*ρ^s)/(1-ρ^2) := by
  apply (eq_div_iff band).mpr
  exact (mul_comm _ _).trans (two_wave_transfer_identity ρ hρ u s)

theorem amplitudes_constant_between (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) {i j : ℕ} (hij : i≤j)
    (flat : ∀ r,i≤r → r<j → a r=ρ+ρ⁻¹) :
    let u := leftTransfer a b
    reflectionA ρ u j=reflectionA ρ u i ∧ reflectionB ρ u j=reflectionB ρ u i := by
  intro u; induction j,hij using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ j hj ih =>
    have b' := transfer_amplitude_steps a b ρ hρ j
    simp only [flat j hj (Nat.lt_succ_self _),sub_self,zero_mul,add_zero,sub_zero] at b'
    have t := ih (fun r hr h => flat r hr (Nat.lt_succ_of_lt h))
    exact ⟨b'.1.trans t.1,b'.2.trans t.2⟩

end
end SlabHeat3D
