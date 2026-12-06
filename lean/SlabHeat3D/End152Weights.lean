import SlabHeat3D.End152Bound
import SlabHeat3D.End152Total
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

include a scale hl in
theorem positive152 : ∀ᶠ n in atTop,0<ε n := by
  filter_upwards [scale.eventually_const_lt hl] with n h
  exact lt_of_le_of_ne (a n) (fun z => by rw [←z] at h; simp at h)

include scale hd aspect hg hl
theorem bulkEnvelope152 (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    ∃ w : ℝ → ℝ,Integrable w ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,
      ‖initial152 p (a n) s (B*n) (η/n) (bulkSumInput (W n s) (wrappedWindow g n) B η β l)‖≤
        ε n*w η := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0,integrable_zero _ _ _,?_⟩
    filter_upwards [fourth_boards p a scale] with n j
    intro s η
    have e := initial152_mix (M:=m n) p (a n) s j.2 (B*n) (η/n) 0 0 0 0
    simp only [zero_smul,add_zero,zero_mul] at e
    simp [bulkSumInput,e]
  | cons u l ih =>
    obtain ⟨w,i,r⟩ := ih
    obtain ⟨d,k,b,_⟩ := smooth_bulk_tail p hd hb ε m a scale aspect g hg (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1)
    refine ⟨fun η => ‖β u η‖*faceCost152 ν B d+w η,
      ((β u).integrable.norm.mul_const _).add i,?_⟩
    filter_upwards [fourth_boards p a scale,positive152 a scale hl,b,r] with n j hp h ih
    intro s η
    let V := W n s
    let X := productInput V (wrappedWindow g n) B η u
    let Y := bulkSumInput V (wrappedWindow g n) B η β l
    have m₀ : ‖energyOp (Matrix.of X)‖≤d := h.choose_spec η
    have q : PairBound X d := row_frame_pair (frame44_op (A:=Matrix.of X) m₀)
    have t := initial152_bound p (a n) s hp hb k q (η/n)
    have e : bulkSumInput V (wrappedWindow g n) B η β (u::l)=β u η • X+(1:ℂ) • Y := by
      simp [bulkSumInput,X,Y]
    rw [e,initial152_mix p (a n) s j.2,one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left t (norm_nonneg _)) (ih s η)).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
