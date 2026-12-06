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

variable {A B : ℝ} {H R : Side}

def BareRowL2 (X : ℝ) (H : Side) (A : ℝ) : Prop :=
  ∀ j,BareL2 (fun k => H (X,k) j) A

def BareRowMax (X : ℝ) (H : Side) (K : ℝ) : Prop :=
  ∀ j,Continuous (fun k : SlabWave => H (X,k) j) ∧ ∀ k : SlabWave,‖H (X,k) j‖≤K

theorem bare_link_right (a : BareRowL2 X H A) (b : BareRowMax X R B) (p : 0≤B) :
    BareL2 (fun k => shiftLink H R (X,k)) (2*(A*B)) := by
  have u (j) := bare_l2_times (a j) ((b j).1.comp continuous_neg) p (fun k => (b j).2 (-k))
  rw [two_mul]
  simp only [shiftLink,Fintype.sum_bool]
  exact bare_l2_add (u true) (u false)

theorem bare_link_left (a : BareRowMax X H A) (p : 0≤A) (b : BareRowL2 X R B) :
    BareL2 (fun k => shiftLink H R (X,k)) (2*(B*A)) := by
  have u (j) := bare_l2_times (bare_l2_reverse (b j)) (a j).1 p (a j).2
  rw [two_mul]
  simp only [shiftLink,Fintype.sum_bool,mul_comm (H _ _)]
  exact bare_l2_add (u true) (u false)

private theorem product_integral {f g : SlabWave → ℂ}
    (a : BareL2 f A) (b : BareL2 g B) :
    Integrable (fun k => ‖f k‖*‖g k‖) waveLaw ∧
    (∫ k,‖f k‖*‖g k‖ ∂waveLaw)≤A*B := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,i⟩ := b
  refine ⟨u.norm.integrable_mul v.norm,?_⟩
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=waveLaw) Real.HolderConjugate.two_two
    (f:=fun k => ‖f k‖) (g:=fun k => ‖g k‖) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using u.norm) (by simpa using v.norm)
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at e
  simp only [Real.rpow_two,←wave_norm_square u,←wave_norm_square v,Real.sqrt_sq (norm_nonneg _)] at e
  exact e.trans (mul_le_mul h i (norm_nonneg _) ((norm_nonneg _).trans h))

/-- The special-to-special line in the 6 contraction needs only an L¹
product. No L² estimate on the product of the two inputs is used. -/
theorem bare_link_entry (a : BareRowL2 X H A) (b : BareRowL2 X R B) (z : RelativeStep) :
    ‖localCoefficient (shiftLink H R) X z‖≤2*(A*B) := by
  let v := fun j (k : SlabWave) => ‖H (X,k) j‖*‖R (reverseWave (X,k)) j‖
  have u (j) : Integrable (v j) waveLaw ∧ (∫ k,v j k ∂waveLaw)≤A*B :=
    product_integral (a j) (bare_l2_reverse (b j))
  rw [localCoefficient,two_mul (A*B)]
  refine (norm_integral_le_of_norm_le ((u true).1.add (u false).1) ?_).trans ?_
  · filter_upwards with k
    have w : ‖stepWave z k‖=1 := by
      simp only [stepWave,norm_mul,show ∀ (n : ℤ) (x : WaveCircle),‖fourier n x‖=1 from
        fun _ _ => Circle.norm_coe _,one_mul]
    rw [norm_mul,Complex.norm_conj,w,mul_one,shiftLink,Fintype.sum_bool]
    simpa only [Pi.add_apply,v,norm_mul] using
      norm_add_le (H (X,k) true*R (reverseWave (X,k)) true) (H (X,k) false*R (reverseWave (X,k)) false)
  · simp only [Pi.add_apply]
    rw [integral_add (u true).1 (u false).1]
    exact add_le_add (u true).2 (u false).2

end
end SlabHeat3D
