import SlabHeat3D.M4TstarData

/-!
# M4: the insertion data of the test along the sequence

`tstar_data` gives, eventually in `k`, insertion data `(a,τ,z)` for `d^{T_*}`. Here they are
chosen once for every `k` (`tstar_fun`), so that the test of slab `k` is one function of `k` and the
energy (`M4EnergySeq`) and the read-back use the same test.
-/

namespace SlabHeat3D
open Filter Topology EulerSum

variable {nS : ℕ → ℕ}

/-- The insertion properties of data `(a,τ,z)` at `T_*(n)` with size exponent `C_0`. -/
def TstarProps (ν C0 : ℝ) (n : ℕ) {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) : Prop :=
  2 ≤ Tst n ∧
  (∀ (s : Bool) (w : SlabWave),‖dT ν (Tst n) w s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν w)))*
      (fourier (z i).1 w.2.1*fourier (z i).2 w.2.2)‖ ≤ Tst n^(-2:ℝ)) ∧
    ∑ i,|a i| ≤ Tst n^C0 ∧ (∀ i,|τ i| ≤ Tst n^C0) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))

/-- **The insertion data chosen along the sequence.** -/
theorem tstar_fun {ν : ℝ} (p : 0<ν) (hn : Tendsto nS atTop atTop) :
    ∃ C0 : ℝ,0 ≤ C0 ∧ Coarse nS (fun k => Tst (nS k)^C0) ∧
    ∃ (ι : ℕ → Type) (hι : ∀ k,Fintype (ι k)) (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ),
      ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k) := by
  obtain ⟨C0,hC0,hco,hev⟩ := tstar_data p hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  have h : ∀ k,∃ (ι : Type) (_ : Fintype ι) (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      N ≤ k → TstarProps ν C0 (nS k) a τ z := by
    intro k
    by_cases hk : N ≤ k
    · obtain ⟨h2,ι,hF,a,τ,z,h1,h3,h4,h5,h6⟩ := hN k hk
      exact ⟨ι,hF,a,τ,z,fun _ => ⟨h2,h1,h3,h4,h5,h6⟩⟩
    · exact ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,fun _ => (0,0),fun h => absurd h hk⟩
  choose ι hι a τ z hp using h
  exact ⟨C0,hC0,hco,ι,hι,a,τ,z,eventually_atTop.2 ⟨N,fun k hk => hp k hk⟩⟩

end SlabHeat3D
