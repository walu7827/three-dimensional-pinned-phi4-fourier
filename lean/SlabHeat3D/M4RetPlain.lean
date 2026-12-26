import SlabHeat3D.M4RetAllS
import SlabHeat3D.M4RetNewest

/-!
# M4: the plain return generator has norm linear in the degree

growing.tex, le:gr-sum: the coarse bound `Y'\le C(1+(m+1)Y)` uses the descent identity with the plain
(unweighted) return generator `G=∫_0^{T'}6\sum_h(KΦ^T)_h`, whose norm is `\le6j∫‖KΦ^T‖`, linear in the
degree `j` (no weight powers). With `‖K(s)Φ(s)^T‖\le g(s)` this is `retG_one_int`: the input
`γ\le C_γj` of `slab_coarse_Y`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem prodOp_update_one_K {j : ℕ} (K : Matrix J J ℝ) (h : Fin j) (W : Ten J j) :
    ‖prodOp (update (fun _ => (1 : Matrix J J ℝ)) h K) W‖ ≤ ‖K‖*‖W‖ := by
  have k := prodOp_norm_le (update (fun _ => (1 : Matrix J J ℝ)) h K) (c:=update (fun _ => 1) h ‖K‖)
    (fun r => by by_cases e : r=h
                 · subst e; simp
                 · simp [update_of_ne e])
    (fun r => by by_cases e : r=h
                 · subst e; simp
                 · simpa [update_of_ne e] using mat_norm_one_le) W
  have e : (∏ r,update (fun _ => (1:ℝ)) h ‖K‖ r)=‖K‖ := by
    rw [prod_update_of_mem (mem_univ h)]; simp
  rwa [e] at k

theorem retG_one_le (Dt : Matrix J J ℝ) (Ur : Matrix I I ℝ) (i : ℕ) (t : ℝ) (v : Ten J (2*i+4)) :
    ‖retG 1 Dt Ur i t v‖ ≤ 6*((2*i+4:ℕ)*(‖(Matrix.of fun x y => newKer Ur⁻¹ (1*flowMat Dt t) x y : Matrix J J ℝ)*
      (flowMat Dt t)ᵀ‖*‖v‖)) := by
  unfold retG
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ h : Fin (2*i+4),‖prodOp (update (fun _ => (1 : Matrix J J ℝ)) h _) v‖
      ≤ ∑ h : Fin (2*i+4),‖(Matrix.of fun x y => newKer Ur⁻¹ (1*flowMat Dt t) x y : Matrix J J ℝ)*(flowMat Dt t)ᵀ‖*‖v‖ :=
        sum_le_sum fun h _ => prodOp_update_one_K _ h v
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- **The plain return generator integrated over the window has norm `\le6j∫g`.** -/
theorem retG_one_int (Dt : Matrix J J ℝ) (Ur : Matrix I I ℝ) (i : ℕ) {T' : ℝ} (hT' : 0 ≤ T') {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 T')
    (hK : ∀ s ∈ Set.Icc 0 T',‖(Matrix.of fun x y => newKer Ur⁻¹ (1*flowMat Dt s) x y : Matrix J J ℝ)*
      (flowMat Dt s)ᵀ‖ ≤ g s) (v : Ten J (2*i+4)) :
    ‖(∫ s in (0)..T',retG 1 Dt Ur i s) v‖ ≤ 6*(2*i+4:ℕ)*(∫ s in (0)..T',g s)*‖v‖ := by
  have hc := retG_cont 1 Dt Ur i
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 T')]
  have h1 : ∀ s ∈ Set.Ioc 0 T',‖retG 1 Dt Ur i s v‖ ≤ 6*(2*i+4:ℕ)*‖v‖*g s := fun s hs => by
    have := retG_one_le Dt Ur i s v
    have h2 := mul_le_mul_of_nonneg_left (hK s ⟨hs.1.le,hs.2⟩) (by positivity : (0:ℝ) ≤ 6*(2*i+4:ℕ)*‖v‖)
    nlinarith [norm_nonneg v]
  refine (intervalIntegral.norm_integral_le_of_norm_le hT' (Filter.Eventually.of_forall fun s hs => h1 s hs)
    (hg.const_mul _)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]; ring

end SlabHeat3D
