import SlabHeat3D.M4Duhamel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# M4: commuting insertions (le:gr-coarse) and the common time (le:gr-shift)

growing.tex, Lemma le:gr-coarse:
> Within a time interval of length `t` spent at level `i`, `l'` insertions
> give exactly `e^{-s_it/n}U(t)^{⊗j_i}(ε²t)^{l'}/l'!·𝒫_{j_i}^{l'}`.
> Proof: The displayed formula holds because `𝒫_j` commutes with `𝖢_j`.

Abstract form (`insertion_formula`): if `A𝒫=𝒫A` and
`Y_0'=AY_0`, `Y_{l+1}'=AY_{l+1}+c𝒫Y_l`, `Y_{l+1}(0)=0`, then
`Y_l(t)=((ct)^l/l!)e^{tA}𝒫^lY_0(0)`. Here `A=n𝖢_j-s_i`, `c=b_0`.
The proof is variation of constants (`var_const`).

growing.tex, proof of Lemma le:gr-shift:
> Unitarity and the first bound give `‖(e^{H𝖩_j}-I)Z‖≤H‖𝖩_jZ‖`.

Abstract form (`exp_sub_one_le`): if `‖e^{sJ}‖≤1` for `0≤s≤H`, then
`‖e^{HJ}z-z‖≤H‖Jz‖`.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Variation of constants:** `Y'=AY+f` ⇒ `Y(t)=e^{tA}Y(0)+∫_0^te^{(t-s)A}f(s)ds`. -/
theorem var_const (A : V →L[ℝ] V) (Y f : ℝ → V) (hf : Continuous f)
    (hY : ∀ t,HasDerivAt Y (A (Y t)+f t) t) (t : ℝ) :
    Y t=NormedSpace.exp (t • A) (Y 0)+∫ s in (0)..t,NormedSpace.exp ((t-s) • A) (f s) := by
  have hc : ∀ s,HasDerivAt (fun s : ℝ => NormedSpace.exp ((t-s) • A))
      ((-1:ℝ) • (NormedSpace.exp ((t-s) • A)*A)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂:=ℝ) A (t-s)
    have h2 : HasDerivAt (fun s : ℝ => t-s) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    exact h1.scomp s h2
  have hG : ∀ s,HasDerivAt (fun s => NormedSpace.exp ((t-s) • A) (Y s))
      (NormedSpace.exp ((t-s) • A) (f s)) s := by
    intro s
    convert (hc s).clm_apply (hY s) using 1
    rw [map_add,neg_one_smul]
    change _ = -(NormedSpace.exp ((t-s) • A) (A (Y s)))+(_+_)
    abel
  have cG : Continuous fun s => NormedSpace.exp ((t-s) • A) (f s) :=
    ((exp_cont A).comp (continuous_const.sub continuous_id)).clm_apply hf
  have ftc := integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (cG.intervalIntegrable 0 t)
  simp only [sub_self,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply,sub_zero] at ftc
  rw [ftc]; abel

/-- **The insertion formula of le:gr-coarse.** -/
theorem insertion_formula (A Pc : V →L[ℝ] V) (hAP : Commute A Pc) (c : ℝ) (Y : ℕ → ℝ → V)
    (hY0 : ∀ t,HasDerivAt (Y 0) (A (Y 0 t)) t)
    (hY : ∀ l t,HasDerivAt (Y (l+1)) (A (Y (l+1) t)+c • Pc (Y l t)) t)
    (hinit : ∀ l,Y (l+1) 0=0) (l : ℕ) (t : ℝ) :
    Y l t=((c*t)^l/l.factorial) • NormedSpace.exp (t • A) ((Pc^l) (Y 0 0)) := by
  have hPe : ∀ r : ℝ,Commute Pc (NormedSpace.exp (r • A)) := fun r =>
    ((hAP.symm.smul_right r)).exp_right
  induction l generalizing t with
  | zero =>
    have h := var_const A (Y 0) (fun _ => 0) continuous_const (fun t => by simpa using hY0 t) t
    simpa using h
  | succ l ih =>
    have hf : Continuous fun s => c • Pc (Y l s) := by
      have : (fun s => c • Pc (Y l s))=fun s => ((c*(c*s)^l/l.factorial)) • NormedSpace.exp (s • A)
          ((Pc^(l+1)) (Y 0 0)) := by
        funext s; rw [ih s,map_smul,smul_smul]
        congr 1
        · ring
        · rw [← ContinuousLinearMap.mul_apply,(hPe s).eq,ContinuousLinearMap.mul_apply,pow_succ',
            ContinuousLinearMap.mul_apply]
      rw [this]
      exact (continuous_const.mul ((continuous_const.mul continuous_id).pow l)).div_const _ |>.smul
        ((ContinuousLinearMap.apply ℝ V _).continuous.comp (exp_cont A))
    have h := var_const A (Y (l+1)) (fun s => c • Pc (Y l s)) hf (hY l) t
    rw [h,hinit,map_zero,zero_add]
    have e : ∀ s,NormedSpace.exp ((t-s) • A) (c • Pc (Y l s))=
        (c*(c*s)^l/l.factorial) • NormedSpace.exp (t • A) ((Pc^(l+1)) (Y 0 0)) := by
      intro s
      rw [ih s]
      simp only [map_smul,smul_smul]
      have h3 : NormedSpace.exp ((t-s) • A) (Pc (NormedSpace.exp (s • A) ((Pc^l) (Y 0 0))))=
          NormedSpace.exp (t • A) ((Pc^(l+1)) (Y 0 0)) := by
        have hc : Commute ((t-s) • A) (s • A) := ((Commute.refl A).smul_left _).smul_right _
        calc NormedSpace.exp ((t-s) • A) (Pc (NormedSpace.exp (s • A) ((Pc^l) (Y 0 0))))
            = (NormedSpace.exp ((t-s) • A)*(Pc*NormedSpace.exp (s • A))) ((Pc^l) (Y 0 0)) := rfl
          _ = (NormedSpace.exp ((t-s) • A)*NormedSpace.exp (s • A)*Pc) ((Pc^l) (Y 0 0)) := by
              rw [(hPe s).eq,mul_assoc]
          _ = NormedSpace.exp (t • A) ((Pc^(l+1)) (Y 0 0)) := by
              let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
              rw [← NormedSpace.exp_add_of_commute hc,← add_smul,sub_add_cancel,pow_succ']; rfl
      rw [h3]; congr 1; ring
    simp_rw [e]
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have : ∫ s in (0)..t,c*(c*s)^l/l.factorial=c^(l+1)/l.factorial*∫ s in (0)..t,s^l := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; rw [mul_pow]; ring
    rw [this,integral_pow,Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **`‖e^{HJ}z-z‖≤H‖Jz‖`** for a contraction semigroup. -/
theorem exp_sub_one_le (J : V →L[ℝ] V) {H : ℝ} (hH : 0 ≤ H)
    (hJ : ∀ s ∈ Icc 0 H,‖NormedSpace.exp (s • J)‖ ≤ 1) (z : V) :
    ‖NormedSpace.exp (H • J) z-z‖ ≤ H*‖J z‖ := by
  have hd : ∀ s : ℝ,HasDerivAt (fun s : ℝ => NormedSpace.exp (s • J) z) (NormedSpace.exp (s • J) (J z)) s := by
    intro s
    have := (ContinuousLinearMap.apply ℝ V z).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (𝕂:=ℝ) J s)
    simpa using this
  have c2 : Continuous fun s => NormedSpace.exp (s • J) (J z) :=
    (ContinuousLinearMap.apply ℝ V (J z)).continuous.comp (exp_cont J)
  have key : NormedSpace.exp (H • J) z-z=∫ s in (0)..H,NormedSpace.exp (s • J) (J z) := by
    have := integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (c2.intervalIntegrable 0 H)
    simpa using this.symm
  rw [key]
  refine (norm_integral_le_of_norm_le_const (C:=‖J z‖) fun s hs => ?_).trans (by simp [abs_of_nonneg hH,mul_comm])
  rw [uIoc_of_le hH] at hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hJ s ⟨hs.1.le,hs.2⟩))

end SlabHeat3D.FiniteMin
