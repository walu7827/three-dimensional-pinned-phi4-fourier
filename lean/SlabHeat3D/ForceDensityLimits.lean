import SlabHeat3D.ForceAverage
import SlabHeat3D.FaceAngularInversion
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

/-- R13 after (114), packet majorant with the n of (112). -/
theorem force_packet_average {ℓ : ℝ} (ε : ℕ → ℝ) (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) (β : 𝓢(ℝ,ℂ)) :
    (∀ n,Integrable (forceWeight 1 ε (fun _ => β) n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*ε n*(∫ η,forceWeight 1 ε (fun _ => β) n η)) atTop (𝓝 0) := by
  have a : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  exact force_average_limit zero_le_one le_rfl ε he scale (fun n => n) Nat.cast_nonneg
    (fun n _ => by linarith [Nat.cast_nonneg (α:=ℝ) n]) (fun _ => β)
    (fun _ => β.integrable) a (fun _ _ => le_rfl)

/-- The face density varies with the slab. R11 (88) pays its first
absolute moment uniformly, retaining N = n+1 from the middle loss. -/
theorem force_face_average {α δ L ℓ : ℝ} (ha : 0<α) (hd : 0<δ) (hl : δ≤L)
    (ε : ℕ → ℝ) (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    let b := fun n => faceAngularDensity n (α*ε n^2) δ L
    (∀ n,Integrable (forceWeight 0 ε b n)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*ε n*(∫ η,forceWeight 0 ε b n η)) atTop (𝓝 0) := by
  intro b
  obtain ⟨K,_,h⟩ := face_density_sequence ha hd hl ε scale
  have i : Integrable (fun x : ℝ => (1+‖x‖)^(-((2:ℕ):ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine force_average_limit le_rfl zero_le_one ε he scale (fun n => (n:ℝ)+1)
    (fun _ => by positivity) ?_ b (fun n => (h n).1) (i.const_mul K) ?_
  · intro n hn
    have p : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  · intro n η
    refine (mul_le_mul_of_nonneg_right ((h n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp

end
end SlabHeat3D
