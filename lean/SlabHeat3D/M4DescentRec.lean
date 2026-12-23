import SlabHeat3D.M4DescentRise

/-!
# M4: the descent of the test tensors along the recursion (le:gr-identities)

growing.tex, le:gr-identities, second line `nε𝖣^↓Z_{i,l}=-b_0(T_ret)Z_{i-1,l}`.
On the recursion `Z_{i+1,0}(r)=∫_0^re^{(r-u)(n𝖢-s)}nε𝖱Z_{i,0}(u)du`
(`recZ_succ_zero`, `duh_eq`), so
`𝖱^*Z_{i+1,0}(r)=nε∫_0^re^{-s(r-u)}𝖱^*e^{n(r-u)𝖢}𝖱Z_{i,0}(u)du` (`rec_slab_descent_zero`),
whose integrand is split by `descent_rise` into the three new legs and the rest.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix
open scoped InnerProductSpace

theorem exp_level_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (X : V →L[ℝ] V) (nn s t : ℝ) :
    NormedSpace.exp (t • (nn • X-s • 1))=Real.exp (-(s*t)) • NormedSpace.exp ((t*nn) • X) := by
  have e1 : t • (nn • X-s • 1)=(t*nn) • X+algebraMap ℝ (V →L[ℝ] V) (-(s*t)) := by
    rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,neg_smul,mul_comm s t]
  rw [e1,exp_shift]

section slab
variable {n M : ℕ} [NeZero M]

/-- **The descent of `Z_{i+1,0}`** as a time integral of `𝖱^*e^{τ𝖢}𝖱Z_{i,0}`. -/
theorem rec_slab_descent_zero (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (sc : ℕ → ℝ)
    {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (S0 : Ten (SlabCoord (Site n M)) 4) (i : ℕ) (r : ℝ) :
    ContinuousLinearMap.adjoint (riseL Ainv (2*i+3)) (recSlab U Ainv ε b0 H sc a τ z χ S0 (i+1) 0 r)=
      ((n:ℝ)*ε) • ∫ u in (0)..r,Real.exp (-(sc (i+1)*(r-u))) •
        ContinuousLinearMap.adjoint (riseL Ainv (2*i+3))
          (NormedSpace.exp (((r-u)*n) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ)
            (riseL Ainv (2*i+3) (recSlab U Ainv ε b0 H sc a τ z χ S0 i 0 u))) := by
  set R := riseL Ainv (2*i+3)
  set Z := recSlab U Ainv ε b0 H sc a τ z χ S0
  set X : Ten (SlabCoord (Site n M)) (2*i+3+3) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+3+3) :=
    cSum (energyDriftMatrix U)ᵀ
  have cZ := rec_slab_cont U Ainv ε b0 H sc a τ z S0 hχ i 0
  have e0 : Z (i+1) 0 r=duh ((n:ℝ) • X-sc (i+1) • 1) (fun u => ((n:ℝ)*ε) • R (Z i 0 u)) r := rfl
  have cf : Continuous fun u => ((n:ℝ)*ε) • R (Z i 0 u) := (R.continuous.comp cZ).const_smul _
  rw [e0,duh_eq _ cf]
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • ((n:ℝ) • X-sc (i+1) • 1)) :=
    (exp_cont _).comp (continuous_const.sub continuous_id)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ ((ce.clm_apply cf).intervalIntegrable 0 r),
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [exp_level_split,ContinuousLinearMap.smul_apply,map_smul,smul_smul]

end slab
end SlabHeat3D
