import SlabHeat3D.M4Insertions

/-!
# M4: the finite recursion of the test (technical.tex)

technical.tex, "A growing-degree test and a finite minimization":
> the test is given by the finite recursion
> `(∂_r-n𝖢_{j_i}+s_i)Z_{i,l}=𝟏_{i=l=0}nεχ𝖱_2O_2^{-1}F+𝟏_{i>0}nε𝖱_{j_{i-1}}Z_{i-1,l}+b_0𝒫_{j_i}Z_{i,l-1}`,
> `Z_i=∑_{l=0}^{P_*}Z_{i,l}`. Here `Z_{i,-1}=0`, the initial data vanish.

Abstract form. `duh A f` is the solution of `Y'=AY+f`, `Y(0)=0`
(`duh_deriv`, `duh_zero`); `levelZ` solves one level in the insertion index,
and `recZ` all levels, with `A_i=n𝖢_{j_i}-s_i`, the rise `R_i` and the insertion
operator `𝒫_i` as inputs (`recZ_eq`).
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The Duhamel solution `Y(r)=e^{rA}∫_0^re^{-uA}f(u)du` of `Y'=AY+f`, `Y(0)=0`. -/
noncomputable def duh (A : V →L[ℝ] V) (f : ℝ → V) (r : ℝ) : V :=
  NormedSpace.exp (r • A) (∫ u in (0)..r,NormedSpace.exp ((-u) • A) (f u))

theorem duh_zero (A : V →L[ℝ] V) (f : ℝ → V) : duh A f 0=0 := by
  simp [duh]

theorem duh_deriv (A : V →L[ℝ] V) {f : ℝ → V} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (duh A f) (A (duh A f r)+f r) r := by
  have cg : Continuous fun u : ℝ => NormedSpace.exp ((-u) • A) (f u) :=
    ((exp_cont A).comp continuous_neg).clm_apply hf
  have hI := integral_hasDerivAt_right (cg.intervalIntegrable 0 r) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
    cg.continuousAt
  have h1 := hasDerivAt_exp_smul_const (𝕂:=ℝ) A r
  convert h1.clm_apply hI using 1
  have c1 : Commute (r • A) ((-r) • A) := ((Commute.refl A).smul_left r).smul_right (-r)
  have e1 : NormedSpace.exp (r • A)*NormedSpace.exp ((-r) • A)=1 := by
    have rad := NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1 (by rw [rad]; exact EMetric.mem_ball.2 (edist_lt_top _ _))
      (by rw [rad]; exact EMetric.mem_ball.2 (edist_lt_top _ _)),← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]
  have e2 : NormedSpace.exp (r • A)*A=A*NormedSpace.exp (r • A) :=
    (((Commute.refl A).smul_left r).exp_left).eq
  simp only [duh]
  rw [e2,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (NormedSpace.exp (r • A)),e1]
  rfl

theorem duh_cont (A : V →L[ℝ] V) {f : ℝ → V} (hf : Continuous f) : Continuous (duh A f) :=
  continuous_iff_continuousAt.mpr fun r => (duh_deriv A hf r).continuousAt

/-- One level of the recursion in the insertion index:
`Y_0'=AY_0+g_0`, `Y_{l+1}'=AY_{l+1}+g_{l+1}+b_0𝒫Y_l`, zero initial data. -/
noncomputable def levelZ (A Pc : V →L[ℝ] V) (b0 : ℝ) (g : ℕ → ℝ → V) : ℕ → ℝ → V
  | 0 => duh A (g 0)
  | l+1 => duh A (fun r => g (l+1) r+b0 • Pc (levelZ A Pc b0 g l r))

theorem levelZ_cont (A Pc : V →L[ℝ] V) (b0 : ℝ) {g : ℕ → ℝ → V} (hg : ∀ l,Continuous (g l)) :
    ∀ l,Continuous (levelZ A Pc b0 g l)
  | 0 => duh_cont A (hg 0)
  | l+1 => duh_cont A ((hg (l+1)).add ((Pc.continuous.comp (levelZ_cont A Pc b0 hg l)).const_smul b0))

theorem levelZ_zero (A Pc : V →L[ℝ] V) (b0 : ℝ) (g : ℕ → ℝ → V) (l : ℕ) : levelZ A Pc b0 g l 0=0 := by
  cases l <;> exact duh_zero _ _

theorem levelZ_deriv0 (A Pc : V →L[ℝ] V) (b0 : ℝ) {g : ℕ → ℝ → V} (hg : ∀ l,Continuous (g l)) (r : ℝ) :
    HasDerivAt (levelZ A Pc b0 g 0) (A (levelZ A Pc b0 g 0 r)+g 0 r) r :=
  duh_deriv A (hg 0) r

theorem levelZ_derivS (A Pc : V →L[ℝ] V) (b0 : ℝ) {g : ℕ → ℝ → V} (hg : ∀ l,Continuous (g l)) (l : ℕ) (r : ℝ) :
    HasDerivAt (levelZ A Pc b0 g (l+1))
      (A (levelZ A Pc b0 g (l+1) r)+g (l+1) r+b0 • Pc (levelZ A Pc b0 g l r)) r := by
  have := duh_deriv A ((hg (l+1)).add ((Pc.continuous.comp (levelZ_cont A Pc b0 hg l)).const_smul b0)) r
  rw [add_assoc]; exact this

end SlabHeat3D.FiniteMin

namespace SlabHeat3D.FiniteMin

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]

/-- **The finite recursion** of technical.tex: level `i`, insertion number `l`,
time `r`. `A_i=n𝖢_{j_i}-s_i`, `𝒫_i` the insertion, `R_i` the rise from level `i` to `i+1`
(with its factor `nε`), `src=nεχ𝖱_2O_2^{-1}F`. -/
noncomputable def recZ (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0) :
    (i : ℕ) → ℕ → ℝ → E i
  | 0 => levelZ (A 0) (Pc 0) b0 (fun l => if l=0 then src else 0)
  | i+1 => levelZ (A (i+1)) (Pc (i+1)) b0 (fun l r => Rs i (recZ A Pc Rs b0 src i l r))

variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0}

theorem recZ_cont (hs : Continuous src) : ∀ i l,Continuous (recZ A Pc Rs b0 src i l)
  | 0 => levelZ_cont _ _ _ fun l => by split_ifs <;> [exact hs; exact continuous_const]
  | i+1 => levelZ_cont _ _ _ fun l => (Rs i).continuous.comp (recZ_cont hs i l)

theorem recZ_zero (i l : ℕ) : recZ A Pc Rs b0 src i l 0=0 := by
  cases i <;> exact levelZ_zero _ _ _ _ _

/-- The recursion at the first level: `Z_{0,0}'=A_0Z_{0,0}+src`,
`Z_{0,l+1}'=A_0Z_{0,l+1}+b_0𝒫_0Z_{0,l}`. -/
theorem recZ_first (hs : Continuous src) (r : ℝ) :
    HasDerivAt (recZ A Pc Rs b0 src 0 0) (A 0 (recZ A Pc Rs b0 src 0 0 r)+src r) r ∧
    ∀ l,HasDerivAt (recZ A Pc Rs b0 src 0 (l+1))
      (A 0 (recZ A Pc Rs b0 src 0 (l+1) r)+b0 • Pc 0 (recZ A Pc Rs b0 src 0 l r)) r := by
  have hg : ∀ l,Continuous ((fun l => if l=0 then src else 0 : ℕ → ℝ → E 0) l) := fun l => by
    dsimp only; split_ifs <;> [exact hs; exact continuous_const]
  refine ⟨by simpa using levelZ_deriv0 (A 0) (Pc 0) b0 hg r,fun l => ?_⟩
  simpa using levelZ_derivS (A 0) (Pc 0) b0 hg l r

/-- The recursion at higher levels: `Z_{i+1,0}'=A_{i+1}Z_{i+1,0}+R_iZ_{i,0}`,
`Z_{i+1,l+1}'=A_{i+1}Z_{i+1,l+1}+R_iZ_{i,l+1}+b_0𝒫_{i+1}Z_{i+1,l}`. -/
theorem recZ_next (hs : Continuous src) (i : ℕ) (r : ℝ) :
    HasDerivAt (recZ A Pc Rs b0 src (i+1) 0) (A (i+1) (recZ A Pc Rs b0 src (i+1) 0 r)+Rs i (recZ A Pc Rs b0 src i 0 r)) r ∧
    ∀ l,HasDerivAt (recZ A Pc Rs b0 src (i+1) (l+1))
      (A (i+1) (recZ A Pc Rs b0 src (i+1) (l+1) r)+Rs i (recZ A Pc Rs b0 src i (l+1) r)+
        b0 • Pc (i+1) (recZ A Pc Rs b0 src (i+1) l r)) r := by
  have hg : ∀ l,Continuous ((fun l r => Rs i (recZ A Pc Rs b0 src i l r)) l) := fun l =>
    (Rs i).continuous.comp (recZ_cont A Pc Rs b0 hs i l)
  exact ⟨levelZ_deriv0 (A (i+1)) (Pc (i+1)) b0 hg r,fun l => levelZ_derivS (A (i+1)) (Pc (i+1)) b0 hg l r⟩

end SlabHeat3D.FiniteMin
