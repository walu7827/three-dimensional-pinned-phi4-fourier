import SlabHeat3D.Return197Average
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))
open Classical
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem layer_sum197 (t : Finset ι) (Y : ι → ComplexSlots J k) :
    layerSize (∑ i ∈ t,Y i)≤∑ i ∈ t,layerSize (Y i) := by
  simp only [layerSize,←sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem discard_bound197 (B : Mat) (b : Bool) (Y : ι → ComplexSlots J (k+3)) :
    layerSize (return197 B b (Equiv.refl _) (symSlots (∑ t,Y t))-kept197 B b Y)≤
      ‖permWeight197 k‖*∑ t,∑ σ ∈ univ.filter (fun σ : P => hasOld197 σ),
        layerSize (send197 B b (triple197 B σ (Y t))) := by
  rw [discard_eq197,smul_layer_size]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (layer_sum197 _ _).trans
  apply sum_le_sum; intro t _
  apply (layer_sum197 _ _).trans
  exact sum_le_sum fun σ _ => sym_layer_size _

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Jₙ" => fun n => SlabCoord (Site n (m n))

/-- Fixed layer only. Reassemble all differentiation choices and
permutations before taking the norm. -/
theorem discard_limit197 {q : ℕ → Prop} [DecidablePred q]
    (B : ∀ n,q n → Matrix (Site n (m n)) (Site n (m n)) ℝ)
    (b : Bool) (Y : ∀ n,q n → ι → ComplexSlots (Jₙ n) (k+3))
    (w : ℕ → ℝ) (wp : ∀ n,0≤w n)
    (h : ∀ t (σ : P),hasOld197 σ →
      Tendsto (fun n => if s : q n then w n*layerSize (send197 (B n s) b (triple197 (B n s) σ (Y n s t)))
        else 0) atTop (𝓝 0)) :
    Tendsto (fun n => if s : q n then w n*
      layerSize (return197 (B n s) b (Equiv.refl _) (symSlots (∑ t,Y n s t))-kept197 (B n s) b (Y n s))
      else 0) atTop (𝓝 0) := by
  have v := (tendsto_finset_sum univ (fun t _ =>
    tendsto_finset_sum (univ.filter (fun σ : P => hasOld197 σ))
      (fun σ hσ => h t σ (mem_filter.mp hσ).2))).const_mul ‖permWeight197 k‖
  simp only [sum_const_zero,mul_zero] at v
  refine squeeze_zero' ?_ ?_ v
  · filter_upwards with n
    split
    · exact mul_nonneg (wp n) (layer_size_nonneg _)
    · exact le_rfl
  filter_upwards with n
  by_cases s : q n
  · simp only [dif_pos s,←mul_sum]
    rw [mul_left_comm ‖permWeight197 k‖]
    exact mul_le_mul_of_nonneg_left (discard_bound197 _ _ _) (wp n)
  · simp only [dif_neg s,sum_const_zero,mul_zero,le_refl]

end
end SlabHeat3D.EulerSum
