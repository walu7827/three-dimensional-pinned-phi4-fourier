import SlabHeat3D.M4InsDesc
import SlabHeat3D.M4NewestGen
import SlabHeat3D.M4TwoRec

/-!
# M4: le:gr-identities, second line, along the recursion

growing.tex, le:gr-identities: `nε𝖣^↓Z_{i,l}=-b_0(T_ret)_{[j_{i-1}]}Z_{i-1,l}` up to negligible
errors. By the allocation formula (`recZ_alloc`) `Z_{i+1,l}(r)` is the sum over the number `m` of
insertions after the last rise; in the harmonic time `t=n(r-u)` (`alloc_harm`) the `m`-th term of
`nε𝖣^↓Z_{i+1,l}(r)` is `b_0∫_0^{nr}((ε²t)^m/m!)e^{-st/n}𝖣^↓e^{t𝖢}𝒫^m𝖱Z_{i,l-m}(r-t/n)dt`
(`desc_alloc`). The term `m=0` is `newest_gen` plus the old part (`old_part_slab`); the terms
`m≥1` are bounded by `ins_desc_slab` with the weight `(ε²t)^m/m!≤ε²te^{ε²t}` (`pow_fact_le`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section harm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The allocation term in harmonic time.** -/
theorem alloc_harm (C P : V →L[ℝ] V) {nn : ℝ} (s0 b0 : ℝ) (hn : 0<nn) (m : ℕ) (f : ℝ → V) (r : ℝ) :
    alloc (nn • C-s0 • 1) P b0 m f r=nn⁻¹ • ∫ t in (0)..(nn*r),((b0*(t/nn))^m/(m.factorial:ℝ)) •
      (Real.exp (-(s0*(t/nn))) • NormedSpace.exp (t • C) ((P^m) (f (r-t/nn)))) := by
  unfold alloc
  set G : ℝ → V := fun τ => ((b0*τ)^m/(m.factorial:ℝ)) •
    (Real.exp (-(s0*τ)) • NormedSpace.exp ((τ*nn) • C) ((P^m) (f (r-τ))))
  have e1 : ∀ u,((b0*(r-u))^m/(m.factorial:ℝ)) • NormedSpace.exp ((r-u) • (nn • C-s0 • 1)) ((P^m) (f u))=G (r-u) := by
    intro u
    have : (r-u) • (nn • C-s0 • (1 : V →L[ℝ] V))=((r-u)*nn) • C+algebraMap ℝ (V →L[ℝ] V) (-(s0*(r-u))) := by
      rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,neg_smul,mul_comm s0 (r-u)]
    rw [this,exp_shift]
    simp only [G,sub_sub_cancel,ContinuousLinearMap.smul_apply]
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_left G r,sub_self,sub_zero]
  have e2 : ∀ t,((b0*(t/nn))^m/(m.factorial:ℝ)) •
      (Real.exp (-(s0*(t/nn))) • NormedSpace.exp (t • C) ((P^m) (f (r-t/nn))))=G (t/nn) := by
    intro t
    simp only [G]
    rw [div_mul_cancel₀ t hn.ne']
  simp_rw [e2]
  rw [intervalIntegral.integral_comp_div G hn.ne',zero_div,mul_div_cancel_left₀ r hn.ne',smul_smul,
    inv_mul_cancel₀ hn.ne',one_smul]

/-- `x^m/m!≤xe^x` for `x≥0`, `m≥1`. -/
theorem pow_fact_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) : x^m/(m.factorial:ℝ) ≤ x*Real.exp x := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+1 := ⟨m-1,by omega⟩
  have h1 := Real.pow_div_factorial_le_exp x hx k
  have hf : (0:ℝ)<(k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hf1 : (k.factorial:ℝ) ≤ ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  calc x^(k+1)/((k+1).factorial:ℝ)=x*(x^k/((k+1).factorial:ℝ)) := by rw [pow_succ]; ring
    _ ≤ x*(x^k/(k.factorial:ℝ)) := by
        gcongr
    _ ≤ x*Real.exp x := mul_le_mul_of_nonneg_left h1 hx

end harm

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The bound of `ins_desc_slab`. -/
def insB (ν : ℝ) (n d m : ℕ) (Sa C κ1 X N A B : ℝ) : ℝ :=
  ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
      (√(physRowConst ν)*((((d+3:ℕ):ℝ)*Sa)^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))))

/-- **A term with `m+1≥1` insertions after the last rise**: in harmonic time its descent is
`b_0∫_0^{nr}w(t)𝖣^↓e^{t𝖢}𝒫^{m+1}𝖱W(r-t/n)dt` with `w=((ε²t)^{m+1}/(m+1)!)e^{-st/n}`, and
`w≤e^{b_0B}\min(1,ε²t)`; so it is at most `|b_0|e^{b_0B}` times the bound of `ins_desc_slab`. -/
theorem ins_alloc_slab (hn : 0<n) {d : ℕ} (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {b0 s C r B T A X Tst : ℝ} (hb0 : b0=n*ε^2) (hs0 : 0 ≤ s) (hc : 0<C)
    (hr : 0 ≤ r) (hrB : r ≤ B) (hTst : n*r+(0+((m+1:ℕ):ℝ)*(H+τmax)) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (W : ℝ → Ten J (d+1)) (hW : Continuous W) (hsym : ∀ u,SlotSymmetric (W u).ofLp)
    (hX : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ X) (hA : 0 ≤ A) (hT : n*r+(0+((m+1:ℕ):ℝ)*(H+τmax)) ≤ T)
    (hTw : ∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (W u) T A) :
    ‖((n:ℝ)*ε) • descL U⁻¹ d (alloc ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s • 1) (grP U H a τ z (d+3)) b0 (m+1)
        (fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (W u)) r)‖ ≤
      abs b0*Real.exp (b0*B)*insB ν n d (m+1) (∑ ν',|a ν'|) C (b0/n) X (n*r) A B := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  set P := grP U H a τ z (d+3)
  set Cw := Real.exp (b0*B)
  have hCw : 0<Cw := Real.exp_pos _
  set c : ℝ → ℝ := fun t => (b0*(t/n))^(m+1)/((m+1).factorial:ℝ)
  set e : ℝ → ℝ := fun t => Real.exp (-(s*(t/n)))
  set x : ℝ → Ten J (d+1) := fun t => W (r-t/n)
  have hx : Continuous x := hW.comp (continuous_const.sub (continuous_id.div_const _))
  set wt : ℝ → ℝ := fun t => Cw⁻¹*(c t*e t)
  have hwt : Continuous wt := continuous_const.mul
    ((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg)))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
  have hV : Continuous fun t => descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) :=
    (descL U⁻¹ d).continuous.comp ((exp_cont _).clm_apply ((P^(m+1)).continuous.comp ((riseL U⁻¹ d).continuous.comp hx)))
  have key : ((n:ℝ)*ε) • descL U⁻¹ d (alloc ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s • 1) P b0 (m+1)
      (fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (W u)) r)=
      (b0*Cw) • ∫ t in (0)..(n*r),wt t • descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) := by
    rw [alloc_harm _ _ s b0 hn' (m+1)]
    have hi : IntervalIntegrable (fun t => (c t*e t) • descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))))
        MeasureTheory.volume 0 (n*r) := ((hwt.const_smul Cw |>.congr fun t => by simp [wt,smul_eq_mul]; field_simp).smul hV).intervalIntegrable _ _
    have e1 : (fun t => ((b0*(t/n))^(m+1)/((m+1).factorial:ℝ)) • (Real.exp (-(s*(t/n))) •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) ((P^(m+1)) (((n:ℝ)*ε) • riseL U⁻¹ d (W (r-t/n))))))=
        fun t => ((n:ℝ)*ε) • ((c t*e t) • ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) := funext fun t => by
      simp only [map_smul,smul_smul,c,e,x,ex]; congr 1; ring
    rw [e1,intervalIntegral.integral_smul,map_smul,map_smul,smul_smul,smul_smul]
    have e2 : (fun t => wt t • descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))))=
        fun t => Cw⁻¹ • ((c t*e t) • descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t))))) :=
      funext fun t => by simp only [wt,smul_smul]
    rw [e2,intervalIntegral.integral_smul,smul_smul,← (descL U⁻¹ d).intervalIntegral_comp_comm]
    · simp only [map_smul]
      congr 1
      rw [hb0]; field_simp
    · exact (((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg))).smul
        ((exp_cont _).clm_apply ((P^(m+1)).continuous.comp ((riseL U⁻¹ d).continuous.comp hx)))).intervalIntegrable _ _
  rw [key,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hCw]
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have hwb : ∀ t ∈ Set.Icc 0 (n*r),0 ≤ wt t ∧ wt t ≤ 1 ∧ wt t ≤ b0/n*t := fun t ht => by
    have hy0 : 0 ≤ b0*(t/n) := mul_nonneg hb (div_nonneg ht.1 hn'.le)
    have hyB : b0*(t/n) ≤ b0*B := by
      refine mul_le_mul_of_nonneg_left ?_ hb
      rw [div_le_iff₀ hn']; nlinarith [ht.2]
    have hc0 : 0 ≤ c t := by positivity
    have he0 : 0<e t := Real.exp_pos _
    have he1 : e t ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ s*(t/n) := mul_nonneg hs0 (div_nonneg ht.1 hn'.le)
      linarith)
    have hexp : Real.exp (b0*(t/n)) ≤ Cw := Real.exp_le_exp.2 hyB
    have hc1 : c t ≤ Cw := (Real.pow_div_factorial_le_exp _ hy0 _).trans hexp
    have hc2 : c t ≤ b0*(t/n)*Cw := (pow_fact_le hy0 (by omega)).trans (mul_le_mul_of_nonneg_left hexp hy0)
    have hce : c t*e t ≤ c t := by nlinarith
    refine ⟨by positivity,?_,?_⟩
    · show Cw⁻¹*(c t*e t) ≤ 1
      rw [inv_mul_le_iff₀ hCw]; linarith
    · show Cw⁻¹*(c t*e t) ≤ b0/n*t
      rw [inv_mul_le_iff₀ hCw]
      calc c t*e t ≤ b0*(t/n)*Cw := hce.trans hc2
        _ = Cw*(b0/n*t) := by ring
  have hI := ins_desc_slab hν hε hs hn dd hH hτmax a τ hτ hτ' z (m+1) hc (by positivity)
    (div_nonneg hb hn'.le) (mul_le_mul_of_nonneg_left hrB hn'.le)
    (fun u hu => decay u ⟨hu.1,hu.2.trans hTst⟩) x hx (fun t => hsym _) wt hwt
    (fun t ht => by rw [abs_of_nonneg (hwb t ht).1]; exact (hwb t ht).2.1)
    (fun t ht => by rw [abs_of_nonneg (hwb t ht).1]; exact (hwb t ht).2.2)
    (fun t ht => hX _ (mem t ht)) hA hT (fun t ht => hTw _ (mem t ht))
  calc abs b0*Cw*‖∫ t in (0)..(n*r),wt t • descL U⁻¹ d (ex t ((P^(m+1)) (riseL U⁻¹ d (x t))))‖
      ≤ abs b0*Cw*insB ν n d (m+1) (∑ ν',|a ν'|) C (b0/n) X (n*r) A B := by
        gcongr
        exact hI
    _ = _ := rfl

theorem energy_root_symm : (U)ᵀ=U := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef hν zero_le_one hε hs).isHermitian.eq

/-- The bound of `old_part_slab`. -/
def oldB (ν : ℝ) (n d : ℕ) (C R Ut Cl κ μ X A B : ℝ) : ℝ :=
  ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
      (√(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut)))

/-- The error of `newest_gen`. -/
def newErr (n i : ℕ) (b0 s r T Zs Zd Cd C0 : ℝ) (g0 : ℝ → ℝ) : ℝ :=
  abs (b0)*(T*(6*((2*i+4:ℕ)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))))+3*((∫ t in T..n*r,6*((2*i+4:ℕ)*g0 t))*Zs)+
        (∫ t in (0)..T,6*((2*i+4:ℕ)*g0 t))*(s*T/n*Zs+T/n*Zd))

/-- **The rise without insertions after it** (`m=0` of the allocation): its descent is
`-b_0(∫_0^TG)W(r)` (the three new legs, `newest_gen`) up to `newErr` and `|b_0|` times the
old part (`old_part_slab`). -/
theorem zero_alloc_slab (hn : 0<n) (i : ℕ) (dd : J) {ι : Type*} [Fintype ι] (H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {b0 s C r B T Zs Zd Cd C0 Ut R Cl κ μ X A T2 : ℝ}
    (hb0 : b0=n*ε^2) (hs0 : 0 ≤ s) (hc : 0<C) (hrB : r ≤ B) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (hU : 0 ≤ Ut) (hUN : Ut ≤ n*r) (hR : 0<R)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (g0 : ℝ → ℝ) (hg0c : Continuous g0) (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖EulerSum.kernel197 U t true‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (W : ℝ → Ten J (2*i+4)) (hW : Continuous W) (hsym : ∀ u,SlotSymmetric (W u).ofLp)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ Zs) (hZd : ∀ u ∈ Set.Icc 0 r,‖W u-W r‖ ≤ (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (W u)‖ ≤ Cd)
    (hX : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ X) (hA : 0 ≤ A) (hT2 : n*r ≤ T2)
    (hTw : ∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (W u) T2 A) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (alloc ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-s • 1) (grP U H a τ z (2*i+3+3)) b0 0
        (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) (W r)‖ ≤
      newErr n i b0 s r T Zs Zd Cd C0 g0+abs b0*oldB ν n (2*i+3) C R Ut Cl κ μ X A B := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have hf : Continuous fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u) :=
    continuous_const.smul ((riseL U⁻¹ (2*i+3)).continuous.comp hW)
  rw [alloc_zero _ hf]
  have h := newest_gen hn (energy_root_symm hν hε hs) ε b0 s i W hW hsym hb0 hs0 hT hTN g0 hg0c hg0 hC0 hZs hZd hZd0 hCd
  dsimp only at h
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have hx : Continuous fun t => W (r-t/n) := hW.comp (continuous_const.sub (continuous_id.div_const _))
  have hwt : Continuous fun t : ℝ => Real.exp (-(s*t/n)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _).neg
  have ho := old_part_slab hν hε hs hn (d:=2*i+3) dd hc hU hUN hR (mul_le_mul_of_nonneg_left hrB hn'.le) decay
    hCl hμ hκ hloc (fun t => W (r-t/n)) hx (fun t => hsym _) (fun t => Real.exp (-(s*t/n))) hwt
    (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      have : 0 ≤ s*t/n := div_nonneg (mul_nonneg hs0 ht.1) hn'.le
      linarith)
    (fun t ht => hX _ (mem t ht)) hA hT2 (fun t ht => hTw _ (mem t ht))
  set Iv := ∫ t in (0)..n*r,Real.exp (-(s*t/n)) • (descL U⁻¹ (2*i+3) (NormedSpace.exp (t • cSum (j:=2*i+3+3) (D)ᵀ)
      (riseL U⁻¹ (2*i+3) (W (r-t/n))))-
      -((6:ℝ) • WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (flowMat (D)ᵀ t) x y) (flowMat (D)ᵀ t)
        (W (r-t/n)).ofLp)))
  have hIv : ‖Iv‖ ≤ oldB ν n (2*i+3) C R Ut Cl κ μ X A B := by
    refine le_of_eq_of_le ?_ ho
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_neg_eq_add]
    rfl
  set Lhs := ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (duh ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-s • 1)
    (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r)
  set Gt := (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) (W r)
  have e : Lhs+b0 • Gt=(Lhs-b0 • Iv+b0 • Gt)+b0 • Iv := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq_of_le rfl h) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hIv (abs_nonneg _)

/-- **le:gr-identities, second line, on the recursion**:
`nε𝖣^↓Z_{i+1,l}(r)=-b_0(∫_0^TG)Z_{i,l}(r)` up to the errors of the newest part, of the old
part and of the `l` allocations with insertions after the last rise. -/
theorem desc_rec (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (i l : ℕ)
    {τmax C r B T Zs Zd Cd C0 Ut R Cl κ μ T2 Tst : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r) (hrB : r ≤ B) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (hU : 0 ≤ Ut) (hUN : Ut ≤ n*r) (hR : 0<R)
    (hTst : n*r+(l:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (g0 : ℝ → ℝ) (hg0c : Continuous g0) (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖EulerSum.kernel197 U t true‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤ Cd)
    (X Aa : ℕ → ℝ) (hX : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ X l')
    (hA : ∀ l',0 ≤ Aa l') (hT2 : n*r+(l:ℝ)*(H+τmax) ≤ T2)
    (hTw : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u) T2 (Aa l')) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      newErr n i b0 (sc (i+1)) r T Zs Zd Cd C0 g0+abs b0*oldB ν n (2*i+3) C R Ut Cl κ μ (X l) (Aa l) B+
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (X (l-(m+1))) (n*r) (Aa (l-(m+1))) B := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  have hZc : ∀ i l,Continuous (Z i l) := fun i l => rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i l
  have hsym : ∀ i l u,SlotSymmetric (Z i l u).ofLp := fun i l u q y =>
    congrArg (fun W => W.ofLp y) (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i l u q)
  have hcomm : Commute ((n:ℝ) • cSum (j:=2*(i+1)+4) (D)ᵀ-sc (i+1) • 1) (grP U H a τ z (2*(i+1)+4)) := by
    have h1 := (grP_comm (n:=n) (M:=M) hν hε hs H a τ z (2*(i+1)+4)).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun T => T v) h1.eq
    simp only [ContinuousLinearMap.mul_apply] at this ⊢
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      map_sub,map_smul,this]
  have hal : Z (i+1) l r=∑ m ∈ range (l+1),alloc ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-sc (i+1) • 1)
      (grP U H a τ z (2*i+3+3)) b0 m (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (Z i (l-m) u)) r := by
    simp only [Z]
    unfold recSlab
    exact recZ_alloc _ _ _ b0 ((hχ.smul (continuous_const (y:=S0)))) i hcomm l r
  rw [hal,map_sum,Finset.smul_sum,sum_range_succ']
  have h0 := zero_alloc_slab hν hε hs hn i dd H a τ z hb0 hsc hc hrB hT hTN hU hUN hR
    (fun u hu => decay u ⟨hu.1,hu.2.trans (by have : (0:ℝ) ≤ (l:ℝ)*(H+τmax) := by positivity
                                              linarith)⟩)
    hCl hμ hκ hloc g0 hg0c hg0 hC0 (Z i l) (hZc i l) (hsym i l) hZs hZd hZd0 hCd (hX l le_rfl) (hA l)
    (by have : (0:ℝ) ≤ (l:ℝ)*(H+τmax) := by positivity
        linarith) (hTw l le_rfl)
  simp only [Nat.sub_zero]
  refine (norm_add_le _ _ |>.trans' (le_of_eq (congrArg norm (add_assoc _ _ _)))).trans ?_
  rw [add_comm (newErr _ _ _ _ _ _ _ _ _ _ _+_)]
  refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)) h0
  have hml : m+1 ≤ l := Nat.succ_le_of_lt (mem_range.mp hm)
  have hml' : ((m+1:ℕ):ℝ)*(H+τmax) ≤ (l:ℝ)*(H+τmax) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (by linarith [hτ'])
  have hHt : 0 ≤ H+τmax := by positivity
  exact ins_alloc_slab hν hε hs hn dd hH hτmax a τ hτ hτ' z m hb0 hsc hc hr hrB (by linarith) decay
    (Z i (l-(m+1))) (hZc i _) (hsym i _) (hX _ (Nat.sub_le _ _)) (hA _) (by linarith)
    (hTw _ (Nat.sub_le _ _))

end

end SlabHeat3D
