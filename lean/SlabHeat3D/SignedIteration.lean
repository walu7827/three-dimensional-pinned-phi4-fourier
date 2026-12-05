import SlabHeat3D.LayerSourceIdentity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

/-- Sum (178) starting at X₂. The terminal values remain inside the
signed expression on the left, in preparation for frequency integration. -/
theorem signed_iteration (e : ℂ) (x m z r : ℕ → ℂ) (p : ℕ)
    (step : ∀ j,0<j → j≤p → x j=m j-z j+e*x (j+1)+r j) :
    x 1+(∑ i ∈ range p,e^i*z (i+1))=
      (∑ i ∈ range p,e^i*(m (i+1)+r (i+1)))+e^p*x (p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,sum_range_succ,←add_assoc,ih (fun j hj le =>
      step j hj (Nat.le_succ_of_le le)),step (p+1) (Nat.succ_pos _) le_rfl,pow_succ]
    ring

theorem signed_iteration_bound {ε h : ℝ} (he : 0≤ε)
    (x m z r : ℕ → ℂ) (v : ℂ) (p : ℕ) (a b : ℝ) (u d : ℕ → ℝ)
    (first : ‖v-x 1‖≤h*a) (last : ‖x (p+1)‖≤h*b)
    (step : ∀ j,0<j → j≤p → x j=m j-z j+(ε:ℂ)*x (j+1)+r j ∧
      ‖m j‖≤h*u j ∧ ‖r j‖≤h*d j) :
    ‖v+(∑ i ∈ range p,(ε:ℂ)^i*z (i+1))‖≤
      h*(a+(∑ i ∈ range p,ε^i*(u (i+1)+d (i+1)))+ε^p*b) := by
  have q := signed_iteration ε x m z r p (fun j hj le => (step j hj le).1)
  rw [show v+(∑ i ∈ range p,(ε:ℂ)^i*z (i+1))=
    (v-x 1)+(x 1+(∑ i ∈ range p,(ε:ℂ)^i*z (i+1))) by abel,q,
    mul_add,mul_add h a,add_assoc,mul_sum]
  apply (norm_add_le _ _).trans (add_le_add first ((norm_add_le _ _).trans _))
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    obtain ⟨_,s,t⟩ := step (i+1) (Nat.succ_pos _) (mem_range.mp hi)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add s t))
      (pow_nonneg he i)).trans_eq (by ring)
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left last (pow_nonneg he p)).trans_eq (by ring)

end
end SlabHeat3D
