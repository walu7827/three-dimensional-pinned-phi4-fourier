import SlabHeat3D.ForceRemoval
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- R13 (112) after (114), on the original middle record. Only
the full second return remains, before the projection in (115). -/
theorem face_second_return_tail {ν ℓ α δ L : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (ha : 0<α) (hd : 0<δ) (hL : δ≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let c := hartreeProfile n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let z := α*ε n^2
      let F := fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (faceHessian U (η/n)))
      let d := fun η => faceAngularDensity n z δ L η*
        sourceRead ν 1 (ε n) (L*n) (η/n) (duhamelForce U c (L*n) (η/n) (F η))
      Integrable d ∧ dist (middleReading z (δ*n) (L*n) (faceCorrelationGap U ν (ε n)))
        ((ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,d η))<r := by
  intro r hr
  let K := forceIntegralCost ν (1/2) (1/2*(1/ν)+1/(2*ν^2))
  obtain ⟨iw,l⟩ := force_face_average ha hd hL ε he scale
  have p := l.const_mul K
  rw [mul_zero] at p
  filter_upwards [force_positive_scale hν hl ε he scale,eventually_gt_atTop 0,
    p.eventually_lt_const hr] with n hp hn small
  refine ⟨hp.2,?_⟩
  intro U c z F d
  have hz : 0<z := mul_pos ha (pow_pos hp.1 _)
  have ht : 0≤L*n := mul_nonneg (hd.le.trans hL) (Nat.cast_nonneg _)
  obtain ⟨i,h⟩ := face_middle_frequency (M:=m n) hν (he n) hp.2 hn hz hd hL
  have j := force_face_frequency_integrable (M:=m n) hν (he n) hp.2 hn ht
    (face_angular_integrable n hz.le hd hL)
  have b (η : ℝ) :
      ‖faceAngularDensity n z δ L η*forceFrequency U c ν (ε n) (L*n) (η/n) (F η)‖≤
        K*forceWeight 0 ε (fun k => faceAngularDensity k (α*ε k^2) δ L) n η := by
    rw [norm_mul,forceWeight,zero_add,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left ((force_frequency_bound _ _ _ _ ht _ _).trans
      (force_face_integral hν (he n) hp.2 hn L η)) (norm_nonneg _)
  have v := force_remove (by positivity : 0≤(n:ℝ)+1) hp.1 (iw n)
    (d:=fun η => sourceRead ν 1 (ε n) (L*n) (η/n) (duhamelForce U c (L*n) (η/n) (F η)))
    i j b
  refine ⟨v.1,?_⟩
  rw [h]
  have y := v.2.trans_lt small
  push_cast at y
  exact y

end
end SlabHeat3D
