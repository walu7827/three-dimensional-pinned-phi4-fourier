import SlabHeat3D.M4TwoLevel
import SlabHeat3D.M4RiseAdj
import SlabHeat3D.M4SymRec

/-!
# M4: le:twoleg along the recursion, the rise step

The rise step of the recursion `Z_{i+1,0}(r)=nε∫_0^re^{(r-u)(n𝖢-s)}𝖱Z_{i,0}(u)du`, in the
harmonic time `t=n(r-u)` (`duh_harm`), is `ε∫_0^{nr}e^{-st/n}e^{t𝖢}𝖱Z_{i,0}(r-t/n)dt`: the
time-averaged rise of le:twoleg with weight `e^{-st/n}≤1`. `rec_read_zero` is `level_read` for it:
`‖D_s(h)Z_{i+1,0}(r)‖≤ε(d+1)(P^{3/2}KX∫_0^{nr}ϱ(t+h₀)dt+√(K'Q))` with `X` the size of the
previous level and `Q` the time-square of its two-leg readings after the additional time `t+h`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor intervalIntegral
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section harm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The Duhamel integral in harmonic time.** -/
theorem duh_harm (C : V →L[ℝ] V) {nn : ℝ} (s0 : ℝ) (hn : 0<nn) {f : ℝ → V} (hf : Continuous f) (r : ℝ) :
    duh (nn • C-s0 • 1) f r=nn⁻¹ • ∫ t in (0)..(nn*r),Real.exp (-(s0*(t/nn))) • NormedSpace.exp (t • C) (f (r-t/nn)) := by
  rw [duh_eq _ hf r]
  set G : ℝ → V := fun τ => Real.exp (-(s0*τ)) • NormedSpace.exp ((τ*nn) • C) (f (r-τ))
  have e1 : ∀ u,NormedSpace.exp ((r-u) • (nn • C-s0 • 1)) (f u)=G (r-u) := by
    intro u
    have : (r-u) • (nn • C-s0 • (1 : V →L[ℝ] V))=((r-u)*nn) • C+algebraMap ℝ (V →L[ℝ] V) (-(s0*(r-u))) := by
      rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,neg_smul,mul_comm s0 (r-u)]
    rw [this,exp_shift]
    simp only [G,sub_sub_cancel,ContinuousLinearMap.smul_apply]
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_left G r,sub_self,sub_zero]
  have e2 : ∀ t,Real.exp (-(s0*(t/nn))) • NormedSpace.exp (t • C) (f (r-t/nn))=G (t/nn) := by
    intro t
    simp only [G]
    rw [div_mul_cancel₀ t hn.ne']
  simp_rw [e2]
  rw [intervalIntegral.integral_comp_div G hn.ne',zero_div,mul_div_cancel_left₀ r hn.ne',smul_smul,
    inv_mul_cancel₀ hn.ne',one_smul]

end harm

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **le:twoleg, the rise step of the recursion**: the two-leg reading of `Z_{i+1,0}(r)`. -/
theorem rec_read_zero (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (i : ℕ)
    (s2 : Fin 2 → Fin (2*i+3+3)) (hs2 : Injective s2) (dd : J) {C r Hh h0 : ℝ}
    (hsc : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r) (hh0 : 0 ≤ h0) (h : Fin 2 → ℝ) (hh : ∀ k,h0 ≤ h k)
    (hH : ∀ k,h k ≤ Hh)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r+Hh),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) {X Q : ℝ}
    (hX : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u‖ ≤ X)
    (hQ : ∀ (s' : Fin 2 → Fin (2*i+3)) (hs' : Injective s'),
      ∫ t in (0)..(n*r),‖readML (prevSlots s') (prevSlots_inj s' hs') (rdCol hν hε hs (fun k => t+h k) p τm)
        (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 (r-t/n))‖^2 ≤ Q) :
    ‖readML s2 hs2 (rdCol hν hε hs h p τm) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) 0 r)‖ ≤
      ε*((((2*i+3:ℕ):ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*
        (∫ t in (0)..(n*r),markDecay (t+h0))+
          Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*Q))) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  have hZc : Continuous (Z i 0) := rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i 0
  have e : Z (i+1) 0 r=ε • ∫ t in (0)..(n*r),Real.exp (-(sc (i+1)*(t/n))) •
      NormedSpace.exp (t • cSum (j:=2*i+3+3) (D)ᵀ) (riseL U⁻¹ (2*i+3) (Z i 0 (r-t/n))) := by
    have e0 : Z (i+1) 0 r=((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-sc (i+1) • 1)
        (fun u => riseL U⁻¹ (2*i+3) (Z i 0 u)) r := by
      rw [← duh_smul]; rfl
    refine e0.trans ?_
    rw [duh_harm (cSum (j:=2*i+3+3) (D)ᵀ) (sc (i+1)) hnr (f:=fun u => riseL U⁻¹ (2*i+3) (Z i 0 u))
      ((riseL U⁻¹ (2*i+3)).continuous.comp hZc) r,smul_smul]
    congr 1
    field_simp
  rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hx : Continuous fun t : ℝ => Z i 0 (r-t/n) := hZc.comp (continuous_const.sub (continuous_id.div_const _))
  refine level_read hν hε hs hn s2 hs2 dd hc (by positivity) hh0 h hh hH decay p τm hτm
    (fun t => Z i 0 (r-t/n)) hx ?_ (fun t => Real.exp (-(sc (i+1)*(t/n))))
    ((continuous_const.mul (continuous_id.div_const _)).neg.rexp) ?_ ?_ hQ
  · intro t q u
    have := rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i 0 (r-t/n) q
    exact congrArg (fun X => X.ofLp u) this
  · intro t ht
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
    exact mul_nonneg hsc (div_nonneg ht.1 hnr.le)
  · intro t ht
    refine hX _ ⟨?_,?_⟩
    · rw [sub_nonneg,div_le_iff₀ hnr]; linarith [ht.2]
    · linarith [div_nonneg ht.1 hnr.le]

end

end SlabHeat3D
