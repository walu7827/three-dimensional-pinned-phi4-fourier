import SlabHeat3D.ReflectedAmplitudes
namespace SlabHeat3D
open Complex
noncomputable section

/-- Wronskian on any physical edge, expressed in the left solution's
amplitudes at that edge and its reflected edge. No threshold division. -/
theorem transfer_wronskian_amplitudes (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0)
    {n k : ℕ} (hk : k≤n) (sym : ∀ r,r≤n → a (n-r)=a r) :
    let u := leftTransfer a b
    let i := k+1
    let j := n-k
    transferDenominator a b n*(ρ*(1-ρ^2))=
      reflectionA ρ u i*reflectionA ρ u j*(ρ⁻¹)^n-reflectionB ρ u i*reflectionB ρ u j*ρ^n := by
  intro u i j
  let A := reflectionA ρ u
  let B := reflectionB ρ u
  have add : i+j=n+1 := by dsimp only [i,j]; omega
  have inv (s : ℕ) : ρ^s*(ρ⁻¹)^s=1 := by rw [←mul_pow,mul_inv_cancel₀ hρ,one_pow]
  have p (s : ℕ) : A s*(ρ⁻¹)^s=u (s+1)-ρ*u s := by dsimp [A,reflectionA]; linear_combination (u (s+1)-ρ*u s)*(inv s)
  have q (s : ℕ) : B s*ρ^s=ρ*(u s-ρ*u (s+1)) := by dsimp [B,reflectionB]; linear_combination (ρ*u s-ρ^2*u (s+1))*(inv s)
  have a0 : A i*A j*(ρ⁻¹)^n=ρ*(A i*(ρ⁻¹)^i)*(A j*(ρ⁻¹)^j) := by
    calc _ = ρ*(A i*A j)*(ρ⁻¹)^(n+1) := by rw [pow_succ]; field_simp
         _ = _ := by rw [←add,pow_add]; ring
  have b0 : B i*B j*ρ^n=ρ⁻¹*(B i*ρ^i)*(B j*ρ^j) := by
    calc _ = ρ⁻¹*(B i*B j)*ρ^(n+1) := by rw [pow_succ]; field_simp
         _ = _ := by rw [←add,pow_add]; ring
  have d := transfer_wronskian_constant a b n sym hk
  change u (i+1)*u (j+1)-u i*u j=transferDenominator a b n at d
  change transferDenominator a b n*_=A i*A j*(ρ⁻¹)^n-B i*B j*ρ^n
  rw [←d,a0,b0,p,p,q,q]; field_simp; ring

end
end SlabHeat3D
