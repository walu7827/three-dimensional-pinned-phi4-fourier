import SlabHeat3D.BareTraceDistance
import SlabHeat3D.BareWickRead
import SlabHeat3D.SlabPolynomialBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bare_branch_cont (P : κ → ScalarMode) (i j : Bool) :
    Continuous (fun z => branchMatrix (scalarPolynomial P) z i j) := by
  simpa only [branch_polynomial_symbol] using slab_symbol_continuous (branchPolynomial P) i j

theorem bare_board_bound (P : κ → ScalarMode) (X : ℝ) :
    ∃ K : ℝ,0≤K ∧ ∀ n M : ℕ,∀ [NeZero M],
      PairBound (fixedBoard (n:=n) (M:=M) (branchPolynomial P) X) K := by
  obtain ⟨K,p,b⟩ := slab_quantize_bound (atPosition X ∘ branchPolynomial P)
  exact ⟨K,p,fun n M _ => matrix_pair_of_action (b n M)⟩

/-- Use the very same approximation in the finite trace and in the
Haar pairing. Its accuracy is chosen before taking the size limit. -/
theorem bare_pair_limit (T : ι → ScalarMode) (X : ℝ)
    (A : ∀ n,Matrix (E n) (E n) ℂ) (f : Sym)
    (c : ∀ i j,Continuous (fun z => f z i j))
    (approx : ∀ r : ℝ,0<r → ∃ (B : ∀ n,Matrix (E n) (E n) ℂ) (g : Sym),
      (∀ n,hsDistance (A n) (B n)≤r) ∧
      (∀ i j,Continuous (fun z => g z i j)) ∧
      (∀ k : SlabWave,∀ i j,‖g (X,k) i j-f (X,k) i j‖≤r) ∧
      Tendsto (fun n => normalWickPair (fixedBoard (branchPolynomial T) X) (B n)) atTop
        (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*barePolarRead g true (X,k) ∂waveLaw))) :
    Tendsto (fun n => normalWickPair (fixedBoard (branchPolynomial T) X) (A n)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*barePolarRead f true (X,k) ∂waveLaw)) := by
  obtain ⟨C,cp,b⟩ := slab_quantize_bound (atPosition X ∘ branchPolynomial T)
  let H := ∫ k : SlabWave,‖scalarPolynomial T (X,k)‖ ∂waveLaw
  have hp : 0≤H := integral_nonneg fun _ => norm_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let K := Real.sqrt 2*C+1+4*H
  have kp : 0<K := by unfold K; positivity
  let r := ε/K
  have rp : 0<r := div_pos ep kp
  obtain ⟨B,g,u,v,w,t⟩ := approx r rp
  have l := bare_pair_error_integral (A:=g) (B:=f) v c X (scalar_polynomial_cont T) w
  filter_upwards [Metric.tendsto_nhds.mp t r rp] with n h
  rw [dist_eq_norm] at h ⊢
  have a := (bare_wick_distance (fixedBoard (branchPolynomial T) X) (A n) (B n)
    cp (b n (m n))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (u n) cp)
      (Real.sqrt_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (lt_of_lt_of_eq (add_lt_add_of_le_of_lt a
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add_of_lt_of_le h l))) ?_)
  change Real.sqrt 2*(C*r)+(r+H*(4*r))=ε
  calc
    _=K*r := by unfold K; ring
    _=ε := mul_div_cancel₀ _ kp.ne'

end
end SlabHeat3D
