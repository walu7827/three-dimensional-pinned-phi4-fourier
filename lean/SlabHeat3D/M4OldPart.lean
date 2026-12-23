import SlabHeat3D.M4NewestT
import SlabHeat3D.M4OldSigma

/-!
# M4: the old part of the descent of a rise (le:gr-identities, second line)

growing.tex, proof of le:gr-identities: "For `i>0`, a descent containing an old leg is read first
through that pair; a descent of three new legs has symmetry factor six and gives `T_ret`."

By `desc_rise_T`, `𝖣^↓e^{t𝖢}𝖱x+6𝖳(t)x=-c_d·Sym Ret U(t)^{⊗}(old)`. The old part is the
average over the rise terms `σ ∉ newest` of `e^{t𝖢}E_σ riseTen x σ` (`old_split`), `Sym` is a
contraction (`norm_symL_le`), so the time average with `|w|≤1` of the old part is at most
`c_d` times the largest return column of one time-averaged rise term (`old_part_int`).
-/

namespace SlabHeat3D
open Finset Function Tensor FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- `Sym` as an operator. -/
def symL (m : ℕ) : Ten J m →L[ℝ] Ten J m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (slotSym v.ofLp)
      map_add' := fun v w => by
        ext t; simp only [slotSym,WithLp.ofLp_add,PiLp.add_apply,Pi.add_apply,sum_add_distrib,add_div]
      map_smul' := fun c v => by
        ext t; simp only [slotSym,WithLp.ofLp_smul,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          ← mul_sum,mul_div_assoc] }

theorem symL_apply (m : ℕ) (v : Ten J m) : (symL m v).ofLp=slotSym v.ofLp := rfl

theorem norm_perm (m : ℕ) (p : Equiv.Perm (Fin m)) (v : Ten J m) :
    ‖(WithLp.toLp 2 (fun t => v.ofLp (slotPerm p t)) : Ten J m)‖=‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (slotPerm p) (fun t => ‖v.ofLp t‖^2)

/-- **`Sym` is a contraction.** -/
theorem norm_symL_le (m : ℕ) (v : Ten J m) : ‖symL m v‖ ≤ ‖v‖ := by
  have hf : (0:ℝ)<(m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have e : symL m v=((m.factorial:ℝ))⁻¹ • ∑ p : Equiv.Perm (Fin m),
      (WithLp.toLp 2 (fun t => v.ofLp (slotPerm p t)) : Ten J m) := by
    ext t; simp [symL_apply,slotSym,div_eq_inv_mul]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf)]
  calc ((m.factorial:ℝ))⁻¹*‖∑ p : Equiv.Perm (Fin m),(WithLp.toLp 2 (fun t => v.ofLp (slotPerm p t)) : Ten J m)‖
      ≤ ((m.factorial:ℝ))⁻¹*∑ p : Equiv.Perm (Fin m),‖v‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => norm_perm m p v))
    _ = ‖v‖ := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
        field_simp

/-- The return column as an operator. -/
def retL (A : Matrix I I ℝ) (d : ℕ) : Ten J (d+3) →L[ℝ] Ten J (d+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (slotReturnColumn A v.ofLp)
      map_add' := fun v w => by
        ext t
        simp only [slotReturnColumn,WithLp.ofLp_add,PiLp.add_apply]
        rcases t 0 with c|c
        · simp
        · simp [slotContract,mul_add,sum_add_distrib]
      map_smul' := fun c v => by
        ext t
        simp only [slotReturnColumn,WithLp.ofLp_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        rcases t 0 with e|e
        · simp
        · simp only [Sum.elim_inr,slotContract,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring }

theorem retL_apply (A : Matrix I I ℝ) (d : ℕ) (v : Ten J (d+3)) : (retL A d v).ofLp=slotReturnColumn A v.ofLp := rfl

theorem sym_ret_smul (A : Matrix I I ℝ) {d : ℕ} (c : ℝ) (v : SlotArray J (d+3)) :
    slotSym (slotReturnColumn A (c • v))=c • slotSym (slotReturnColumn A v) := by
  have e : slotReturnColumn A (c • v)=c • slotReturnColumn A v := funext fun s =>
    congrFun (congrArg WithLp.ofLp (map_smul (retL A d) c (WithLp.toLp 2 v))) s
  rw [e]
  funext t
  simp only [slotSym,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]

theorem norm_retL (A : Matrix I I ℝ) (d : ℕ) (v : Ten J (d+3)) :
    ‖retL A d v‖=√(∑ t,slotReturnColumn A v.ofLp t^2) := by
  rw [EuclideanSpace.norm_eq]; simp [retL_apply,sq_abs]

end

section Site
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "JS" => SlabCoord (Site n M)

/-- **The old part as an average of rise terms.** For symmetric `x`,
`𝖣^↓e^{τ𝖢}𝖱x+6𝖳(τ)x=-(c_d/(d+3)!)·Sym Ret ∑_{σ∉newest} e^{τ𝖢}E_σ x`, `c_d=(d+3)!/(d+1)!·(d+1)²`. -/
theorem old_split (A : Matrix S S ℝ) (Mm : Matrix JS JS ℝ) (τ : ℝ) (d : ℕ) (dd : JS) (x : Ten JS (d+1))
    (hx : SlotSymmetric x.ofLp) :
    descL A d (NormedSpace.exp (τ • cSum (j:=d+3) Mm) (riseL A d x))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (flowMat Mm τ)) (flowMat Mm τ) x.ofLp)=
      (-((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2/((d+3).factorial:ℝ))) •
        symL (d+1) (retL A d (∑ σ ∈ univ \ EulerSum.newest197 d,NormedSpace.exp (τ • cSum (j:=d+3) Mm)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x)))) := by
  have hf : allFlow (flowMat Mm τ) (oldIns A x.ofLp)=((((d+3).factorial:ℝ))⁻¹) •
      (∑ σ ∈ univ \ EulerSum.newest197 d,NormedSpace.exp (τ • cSum (j:=d+3) Mm)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x))).ofLp := by
    funext t
    simp only [WithLp.ofLp_sum,Finset.sum_apply,exp_cSum_genFlow,Pi.smul_apply,smul_eq_mul,allFlow,
      Tensor.genFlow,oldIns]
    simp only [insJ_rise,mul_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun s _ => ?_
    rw [show (fun l => riseTenL σ dd l x)=riseTen x.ofLp σ dd from funext fun l => rfl,insJ_rise]
    ring
  set W := ∑ σ ∈ univ \ EulerSum.newest197 d,NormedSpace.exp (τ • cSum (j:=d+3) Mm)
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x)) with hW
  have hl : slotSym (slotReturnColumn A (allFlow (flowMat Mm τ) (oldIns A x.ofLp)))=
      ((((d+3).factorial:ℝ))⁻¹) • (symL (d+1) (retL A d W)).ofLp := by
    rw [hf,sym_ret_smul]; rfl
  ext t
  have h := desc_rise_T A Mm τ d x hx
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h,hl,← hW]
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- **The time average of the old part.** With `|·|`-free weight `w`, the old part of
`∫_0^Nw(t)(𝖣^↓e^{t𝖢}𝖱x(t)+6𝖳(t)x(t))dt` is at most `c_d` times a bound `B` of the return columns
of the time-averaged rise terms `Y_σ=∫_0^Nw\,e^{t𝖢}E_σx(t)`, `σ∉newest`. -/
theorem old_part_int (A : Matrix S S ℝ) (Mm : Matrix JS JS ℝ) (d : ℕ) (dd : JS) (x : ℝ → Ten JS (d+1))
    (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp) (wt : ℝ → ℝ) (hwt : Continuous wt) (N : ℝ)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hB : ∀ σ ∈ univ \ EulerSum.newest197 d,√(∑ t,slotReturnColumn A (∫ t in (0)..N,wt t •
      NormedSpace.exp (t • cSum (j:=d+3) Mm) (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l)
        (fun l => riseTenL σ dd l (x t)))).ofLp t^2) ≤ Bd) :
    ‖∫ t in (0)..N,wt t • (descL A d (NormedSpace.exp (t • cSum (j:=d+3) Mm) (riseL A d (x t)))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (flowMat Mm t)) (flowMat Mm t) (x t).ofLp))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*Bd := by
  set c := (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2
  set E := fun (σ : Equiv.Perm (Fin (d+3))) (t : ℝ) => NormedSpace.exp (t • cSum (j:=d+3) Mm)
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l (x t)))
  have hE : ∀ σ,Continuous fun t => wt t • E σ t := fun σ => by
    have hI : Continuous fun t => insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l)
        (fun l => riseTenL σ dd l (x t)) := by
      unfold insJ
      exact continuous_finset_sum _ fun l _ => (ContinuousLinearMap.continuous _).comp
        ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
          ((riseTenL σ dd l).continuous.comp hx)))
    exact hwt.smul ((FiniteMin.exp_cont _).clm_apply hI)
  set L := symL (d+1) ∘L retL A d
  have hsplit : ∀ t,wt t • (descL A d (NormedSpace.exp (t • cSum (j:=d+3) Mm) (riseL A d (x t)))+
      (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (flowMat Mm t)) (flowMat Mm t) (x t).ofLp))=
        (-(c/((d+3).factorial:ℝ))) • L (∑ σ ∈ univ \ EulerSum.newest197 d,wt t • E σ t) := fun t => by
    rw [old_split A Mm t d dd (x t) (hsym t),← Finset.smul_sum,map_smul,smul_comm]
    rfl
  simp_rw [hsplit]
  rw [intervalIntegral.integral_smul,L.intervalIntegral_comp_comm
      ((continuous_finset_sum _ fun σ _ => hE σ).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum fun σ _ => (hE σ).intervalIntegrable _ _,norm_smul,map_sum]
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by exact_mod_cast (d+3).factorial_pos
  have hc : 0 ≤ c := by positivity
  rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hc hf.le)]
  have hcard : ((univ \ EulerSum.newest197 d).card:ℝ) ≤ ((d+3).factorial:ℝ) := by
    have := card_le_univ (univ \ EulerSum.newest197 d)
    rw [Fintype.card_perm,Fintype.card_fin] at this
    exact_mod_cast this
  calc c/((d+3).factorial:ℝ)*‖∑ σ ∈ univ \ EulerSum.newest197 d,L (∫ t in (0)..N,wt t • E σ t)‖
      ≤ c/((d+3).factorial:ℝ)*∑ σ ∈ univ \ EulerSum.newest197 d,Bd := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun σ hσ => ?_)
        refine (norm_symL_le _ _).trans ?_
        exact (norm_retL A d _).le.trans (hB σ hσ)
    _ = c/((d+3).factorial:ℝ)*(((univ \ EulerSum.newest197 d).card:ℝ)*Bd) := by
        rw [sum_const,nsmul_eq_mul]
    _ ≤ c/((d+3).factorial:ℝ)*(((d+3).factorial:ℝ)*Bd) := by gcongr
    _ = c*Bd := by field_simp

end Site

section Slab
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The old part of the descent of a rise on the slab** (le:gr-identities, second line): every
rise term `σ∉newest` is read through a pair containing its old leg (`rc_old_sigma`). -/
theorem old_part_slab (hn : 0<n) {d : ℕ} (dd : J)
    {C N Ut R B : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hNT : N ≤ T) (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A) :
    ‖∫ t in (0)..N,wt t • (descL (U)⁻¹ d (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) (riseL (U)⁻¹ d (x t)))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer (U)⁻¹ (flowMat (D)ᵀ t)) (flowMat (D)ᵀ t) (x t).ofLp))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
      (√(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut))) := by
  have hN : 0 ≤ N := hU.trans hUN
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have := EulerSum.delay193_pos hU
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hP := physRowConst_nonneg ν
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  refine old_part_int (U)⁻¹ (D)ᵀ d dd x hx hsym wt hwt N (by positivity) fun σ hσ => ?_
  have hσ' : EulerSum.hasOld197 σ := by
    simpa [EulerSum.newest197] using hσ
  exact rc_old_sigma hν hε hs hn σ hσ' dd hc hU hUN hR hNB decay hCl hμ hκ hloc x hx wt hwt hw1 hX hA hNT hTw

end Slab

end SlabHeat3D
