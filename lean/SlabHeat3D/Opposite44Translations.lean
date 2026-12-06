import SlabHeat3D.Opposite44Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)

/-- R11 (93)–(96) for fixed finite translations, as used twice in R14
(125). The small-coupling range is obtained on the original sequence.
Weights may depend on both the board and the time. -/
theorem r14_opposite_translations {ν ℓ A : ℝ} (p : 0<ν)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤e n)
    (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
    (swap : swaps44 F) (B : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ h : 3*e n<ν^4,
      let E := evolutionMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) h) (n*t)
      absDiag44 (board44 L*E*board44 F*(board44 R*E)ᵀ)<δ ∧
      ∀ w : SlabCoord (Site n (m n)) → ℂ,(∀ i,‖w i‖≤1) →
        ‖Matrix.trace (Eᴴ*(board44 R)ᵀ*Matrix.diagonal w*board44 L*E*board44 F) /
          (slabVolume n (m n):ℂ)‖<δ := by
  have u := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at u
  have small := u.eventually_lt_const (by positivity : 0<ν^4)
  let x := fun n => if 3*e n<ν^4 then e n else 0
  have b (n) : 0≤x n := by unfold x; split; exact a n; exact le_rfl
  have s (n) : 3*x n<ν^4 := by unfold x; split; assumption; rw [mul_zero]; positivity
  have v : Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [x,h])
  filter_upwards [opposite44_limit L R F p b s v (clock_transverse_growth ha m aspect) swap B]
    with t lim
  intro δ pos
  filter_upwards [small,lim.eventually_lt_const pos] with n h d
  have eqn (y z : ℝ) (hy : 0≤y) (hz : 0≤z) (sy : 3*y<ν^4) (sz : 3*z<ν^4)
      (g : y=z) : hartreeEnergyRoot n (m n) p zero_le_one hy sy=
        hartreeEnergyRoot n (m n) p zero_le_one hz sz := by subst z; rfl
  rw [eqn _ _ (b n) (a n) (s n) h (if_pos h)] at d
  exact ⟨h,d,fun w hw => (opposite44_weight _ _ _ _ _ w hw).trans_lt d⟩

end
end SlabHeat3D.EulerSum
