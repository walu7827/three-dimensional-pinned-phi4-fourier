import SlabHeat3D.M4DirLevelW
import SlabHeat3D.M4DirSnBd

/-!
# M4, pr:dir-energy: choosing the parameters of one level

Four elementary choices, used in the order of the paper (`T`, then the cut depths `R`, the
cut-off `N_r`, then `n`): `D(1+T)^{-1/6}\le x` for `T` large (`choose_T`), `Ae^{-cR}\le x` for `R`
large (`choose_R`), `A(12/(N+1))^{1/4}\le x` for `N` large (`choose_N`), `a/n\le x` for `n` large
(`choose_n`).
-/

namespace SlabHeat3D
noncomputable section

theorem choose_T {D x : ℝ} (hx : 0<x) : ∃ T : ℝ,0 ≤ T ∧ D*(1+T)^(-(1:ℝ)/6) ≤ x := by
  have h : Filter.Tendsto (fun T : ℝ => D*(1+T)^(-(1:ℝ)/6)) Filter.atTop (nhds (D*0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
      (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).const_mul D |>.congr fun T => by
        simp only [Function.comp,neg_div,id]
  rw [mul_zero] at h
  obtain ⟨T,hT⟩ := (h.eventually (ge_mem_nhds hx)).and (Filter.eventually_ge_atTop 0) |>.exists
  exact ⟨T,hT.2,hT.1⟩

theorem choose_R {A c x : ℝ} (hc : 0<c) (hx : 0<x) : ∃ R : ℕ,∀ R' ≥ R,A*Real.exp (-c*R') ≤ x := by
  have h : Filter.Tendsto (fun R : ℕ => A*Real.exp (-c*R)) Filter.atTop (nhds (A*0)) := by
    refine Filter.Tendsto.const_mul A ?_
    have h0 : Filter.Tendsto (fun R : ℕ => -c*(R:ℝ)) Filter.atTop Filter.atBot := by
      have := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
      exact (Filter.tendsto_neg_atTop_atBot.comp this).congr fun R => by simp [Function.comp,neg_mul]
    exact Real.tendsto_exp_atBot.comp h0
  rw [mul_zero] at h
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (h.eventually (ge_mem_nhds hx))
  exact ⟨R,hR⟩

theorem choose_N {A x : ℝ} (hx : 0<x) : ∃ N : ℕ,∀ N' ≥ N,A*(12/((N':ℝ)+1))^(1/4:ℝ) ≤ x := by
  have h1 : Filter.Tendsto (fun N : ℕ => 12/((N:ℝ)+1)) Filter.atTop (nhds 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (12:ℝ)
    have e : (fun N : ℕ => 12/((N:ℝ)+1))=(fun N : ℕ => 12/((N+1:ℕ):ℝ)) := by funext N; push_cast; ring
    rw [e]; exact this.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun N : ℕ => A*(12/((N:ℝ)+1))^(1/4:ℝ)) Filter.atTop (nhds (A*0)) := by
    refine Filter.Tendsto.const_mul A ?_
    have := (Real.continuousAt_rpow_const 0 (1/4:ℝ) (Or.inr (by norm_num))).tendsto.comp h1
    simpa [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using this
  rw [mul_zero] at h2
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h2.eventually (ge_mem_nhds hx))
  exact ⟨N,hN⟩

theorem choose_n {a x : ℝ} (ha : 0 ≤ a) (hx : 0<x) : ∃ N : ℕ,∀ n ≥ N,a/(n:ℝ) ≤ x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (a/x)
  refine ⟨N,fun n hn => ?_⟩
  have hn' : a/x < n := hN.trans_le (by exact_mod_cast hn)
  have hnp : (0:ℝ) < n := (div_nonneg ha hx.le).trans_lt hn'
  rw [div_le_iff₀ hnp]
  rw [div_lt_iff₀ hx] at hn'
  linarith

open Finset Matrix EulerSum Tensor in
/-- **The symbol coefficients are monotone**: `a\le a'`, `b\le b'` give
`W_h(aI+bE_R)\le W_h(a'I+b'E_R)`. -/
theorem wLeg_coef_mono {n M : ℕ} [NeZero M] {j : ℕ} {S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hS : S.PosSemidef) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (R : ℕ) (h : Fin j)
    (Z : Ten (SlabCoord (Site n M)) j) :
    wLeg S h (a • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+b • faceBand (n:=n) (M:=M) R) Z ≤
      wLeg S h (a' • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+b' • faceBand (n:=n) (M:=M) R) Z := by
  refine wLeg_mono_bil hS (fun y => ?_) h Z
  rw [bil_add,bil_add,bil_smul,bil_smul,bil_smul,bil_smul,bil_one_eq]
  have h1 : 0 ≤ ∑ x,y x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ bil (faceBand (n:=n) (M:=M) R) y y := by
    rw [faceBand_bil]; exact sum_nonneg fun x _ => by split_ifs <;> positivity
  nlinarith [mul_le_mul_of_nonneg_right ha h1,mul_le_mul_of_nonneg_right hb h2]

end
end SlabHeat3D
