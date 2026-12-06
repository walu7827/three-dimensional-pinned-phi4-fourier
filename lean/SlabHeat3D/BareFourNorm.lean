import SlabHeat3D.BareSliceNorm
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

variable {a b c d : Fn} {A B C D : ℝ}

/-- Two maximum entries, two spatial square sums. This also proves
absolute summability when the fourth line is only a Fourier coefficient
of an L¹ product. -/
theorem bare_four_norm (p : 0≤A) (q : 0≤B)
    (u : ∀ z,‖localCoefficient a X z‖≤A) (v : ∀ z,‖localCoefficient b X z‖≤B)
    (w : BareL2 (fun k => c (X,k)) C) (y : BareL2 (fun k => d (X,k)) D) :
    ‖localFour a b c d X‖≤A*B*(C*D) := by
  let f := fun z => localCoefficient a X z*localCoefficient b X z*
    localCoefficient c X z*localCoefficient d X z
  have e (s : Finset RelativeStep) : ∑ z ∈ s,‖f z‖≤A*B*(C*D) := by
    have g := bare_l2_square w s
    have h := bare_l2_square y s
    calc
      _ ≤ ∑ z ∈ s,A*B*(‖localCoefficient c X z‖*‖localCoefficient d X z‖) := by
        apply sum_le_sum
        intro z _
        simp only [f,norm_mul,←mul_assoc]
        gcongr
        · exact u z
        · exact v z
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
          (mul_le_mul g h (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans g))) (mul_nonneg p q)
  have t := (summable_of_sum_le (fun _ => norm_nonneg _) e).of_norm
  exact le_of_tendsto' t.hasSum.norm (fun s => (norm_sum_le _ _).trans (e s))

theorem bare_six_norm (p : 0≤A) (q : 0≤B)
    (u : ∀ z,‖localCoefficient a X z‖≤A) (v : ∀ z,‖localCoefficient b X z‖≤B)
    (w : BareL2 (fun k => a (X,k)) C) :
    ‖localFour a a a b X‖≤A*B*(C*C) := by
  have e : localFour a a a b X=localFour a b a a X :=
    tsum_congr fun _ => by ring
  rw [e]
  exact bare_four_norm p q u v w w

end
end SlabHeat3D
