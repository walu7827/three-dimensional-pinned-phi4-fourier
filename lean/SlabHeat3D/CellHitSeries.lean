import SlabHeat3D.ExitFlux
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem cell_hit_sum (p : 0<ν) (ℓ T : ℝ) (f : PacketPoint → ℂ) :
    ∀ᵐ x ∂ρ, (∑' j,cellHit ν ℓ T j f x)=forwardHistory ν ℓ (T,x)*f x ∧
      ∀ N : ℕ, ∑ j ∈ Finset.range N,‖cellHit ν ℓ T j f x‖≤(1/2)*‖f x‖ := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=cellLaw)).ae exit_wave_regular] with x hk
  rcases x with ⟨X,u,y,z⟩
  change Real.sin (normalAngle u)≠0 at hk
  let k := normalAngle u
  let d := limitingNormalMass ν y z
  have e := face_read_ray ν ℓ X k y z true (fun t => hitBy t T)
  rw [if_neg hk,show (k:WaveCircle)=u from normal_angle_coe u] at e
  constructor
  · unfold cellHit
    rw [tsum_mul_right]
    exact congrArg (· * f (X,u,y,z)) e.symm
  · intro N
    have a := hit_mass_sum (limit_mass_positive p y z) hk true
    have b := a.summable.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
    rw [a.tsum_eq] at b
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [cellHit,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hit_test_bound (F:=fun t => hitBy t T) (fun t => hit_by_bound t T) d X ℓ k true j)
      (norm_nonneg _)

end
end SlabHeat3D
