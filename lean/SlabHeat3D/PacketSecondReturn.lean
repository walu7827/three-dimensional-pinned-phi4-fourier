import SlabHeat3D.ForceRemoval
import SlabHeat3D.WeakSourceFrequency
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

open scoped SchwartzMap

/-- R13 between (114) and (115), for the left side of the weak
equation. Keep the original test and the entire real last slot. -/
theorem packet_second_return_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hL : 0≤L)
    (hb : 0≤B) (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
        let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
        let C := hartreeProfile n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
        let u := wrappedWindow g n
        let Q := packetTest U u f
        let F := fun η => energyAppellTensor U (referenceGibbs U)
          (halfSlots (bulkHessian U (packetHessian u f) B (η/n)))
        let d := fun η => β η*sourceRead ν 1 (ε n) (B*n) (η/n)
          (duhamelForce U C (B*n) (η/n) (F η))
        Integrable d ∧ dist ((ε n:ℂ)^2*n*∫ η,d η)
          (∫ t in Ioc 0 (ℓ*B),ψ t*(responseAtTest ν (ε n) ℓ Q t-zeroCollisionPair ν ℓ t f))<r := by
  obtain ⟨β,inv,tail⟩ := weak_source_frequency_tail hν hl hL hb ε m he scale aspect g hg c cp sp
  refine ⟨β,inv,?_⟩
  intro r hr
  obtain ⟨A,a⟩ := packet_symbol_bounded c
  let K := forceIntegralCost ν (B*|A|) (B*|A| *(1/ν)+(2+B)*(|A| *(1/ν)*(1/ν)))
  obtain ⟨iw,l⟩ := force_packet_average ε he scale β
  have p := l.const_mul K
  rw [mul_zero] at p
  filter_upwards [force_positive_scale hν hl ε he scale,eventually_gt_atTop 0,wrapped_unit g hg,
    p.eventually_lt_const (half_pos hr),tail _ (half_pos hr)] with n hp hn hu small h
  obtain ⟨hs,i,q⟩ := h
  refine ⟨hs,?_⟩
  intro U C u Q F d
  have ht : 0≤B*n := mul_nonneg hb (Nat.cast_nonneg _)
  have j := force_packet_frequency_integrable (M:=m n) hν (he n) hs hn hb β.integrable
    (packetHessian u f)
  have b (η : ℝ) :
      ‖β η*forceFrequency U C ν (ε n) (B*n) (η/n) (F η)‖≤
        K*forceWeight 1 ε (fun _ => β) n η := by
    rw [norm_mul,forceWeight,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left ((force_frequency_bound _ _ _ _ ht _ _).trans
      (force_packet_integral hν (he n) hs hn hb (abs_nonneg A) hu c
        (fun x hx => (a x hx).trans (le_abs_self _)) η)) (norm_nonneg _)
  have v := force_remove (Nat.cast_nonneg n) hp.1 (iw n)
    (d:=fun η => sourceRead ν 1 (ε n) (B*n) (η/n) (duhamelForce U C (B*n) (η/n) (F η)))
    i j b
  have y := v.2.trans_lt small
  rw [Complex.ofReal_natCast,dist_comm] at y
  exact ⟨v.1,lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add y q).trans_eq (add_halves r))⟩

end
end SlabHeat3D
