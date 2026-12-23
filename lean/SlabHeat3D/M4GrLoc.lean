import SlabHeat3D.M4GrShiftPer
import SlabHeat3D.Pos208Minimum
import SlabHeat3D.Loss208Marginal
import SlabHeat3D.BareTimeTail

/-!
# M4, le:gr-loc: the loss multiplier and the real part of (gr-P)

growing.tex, le:gr-loc, fourth line: `|b_0Re⟨Z,𝒫_jZ⟩+b_0⟨Z,Λ_{[j]}Z⟩|≤CjT^{-1/6}‖Z‖²+negligible`,
and "By Lemma le:lambda there are `0<c<C` with `cj‖Z‖²≤⟨Z,Λ_{[j]}Z⟩≤Cj‖Z‖²`".

`Λ=λ` acts on one leg as the multiplier with symbol `λ(k)=-Re d_s(k)` (dressed.tex le:lambda,
`loss208`; independent of `s` by `loss_both208`). On the periodic eigenbasis
`⟨Z,X_{[j]}Z⟩=∑_α Re(∑_iσ(α_i))|c_α|²` for any polarization-diagonal multiplier `X` with symbol
`σ` (`inner_mult`). Hence `⟨Z,(D_T)_{[j]}Z⟩+⟨Z,Λ_{[j]}Z⟩=∑_α∑_iRe(d^T-d)(α_i)|c_α|²`, and
`|d^T-d|≤3∫_T^∞|h_t|≤18C(1+T)^{-1/6}` (`dT_tail`). With le:gr-shift's second bound this is the
fourth line (`gr_loc_fourth`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-! ### Polarization-diagonal multipliers -/

/-- The real multiplier with symbol `σ` on the periodic eigenbasis. -/
def multM (σ : SlabGrid n M × Bool → ℂ) : Matrix J J ℝ :=
  fun x y => (∑ β,σ β*pe β x*conj (pe β y)).re

theorem DT_eq (ν T : ℝ) : DT (n:=n) (M:=M) ν T=multM (dsym ν T) := rfl

theorem multM_real {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) (x y : J) :
    ((multM σ x y:ℝ):ℂ)=∑ β,σ β*pe β x*conj (pe β y) := by
  have : conj (∑ β,σ β*pe β x*conj (pe β y))=∑ β,σ β*pe β x*conj (pe β y) := by
    rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
    refine sum_congr rfl fun β _ => ?_
    rw [hσ,← pe_conj,← pe_conj,Complex.conj_conj]
    simp only [map_mul,Complex.conj_conj]
  exact Complex.conj_eq_iff_re.mp this

theorem multM_left {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) :
    LeftEig pe (multM σ) σ := by
  intro β s
  simp only [multM_real hσ,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(σ β'*pe β' x*conj (pe β' s))=σ β'*conj (pe β' s)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq]
  simp

theorem tcoef_mult {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) {j : ℕ} (Z : Ten J j)
    (α : Fin j → SlabGrid n M × Bool) : tcoef pe (cSum (multM σ) Z) α=(∑ i,σ (α i))*tcoef pe Z α := by
  rw [cSum,ContinuousLinearMap.sum_apply,tcoef_sum]
  simp only [tcoef_left (multM_left hσ),sum_mul]

/-- **Parseval for the inner product** of real tensors. -/
theorem tinner {j : ℕ} (A B : Ten J j) :
    inner ℝ A B=(∑ α,conj (tcoef pe A α)*tcoef pe B α).re := by
  have p1 := tparseval pe_orth pe_compl (A+B)
  have p2 := tparseval pe_orth pe_compl (A-B)
  have e : ‖A+B‖^2-‖A-B‖^2=4*inner ℝ A B := by
    rw [@norm_add_sq_real,@norm_sub_sq_real]; ring
  have f : ∀ a b : ℂ,‖a+b‖^2-‖a-b‖^2=4*(conj a*b).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_sub]
    simp [Complex.mul_re]; ring
  have : 4*inner ℝ A B=4*(∑ α,conj (tcoef pe A α)*tcoef pe B α).re := by
    rw [← e,p1,p2,← sum_sub_distrib,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [tcoef_add,tcoef_sub,f]
  linarith

theorem inner_mult {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) {j : ℕ} (Z : Ten J j) :
    inner ℝ Z (cSum (multM σ) Z)=∑ α,(∑ i,σ (α i)).re*‖tcoef pe Z α‖^2 := by
  rw [tinner,Complex.re_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [tcoef_mult hσ,← mul_assoc,mul_comm (conj _),mul_assoc,mul_comm (conj _),Complex.mul_conj',
    ← Complex.ofReal_pow,Complex.re_mul_ofReal]

/-! ### The loss multiplier `Λ` -/

theorem d206_refl1 {ν : ℝ} (p : 0<ν) (k : SlabWave) (s : Bool) : d206 ν (refl1 k) s=d206 ν k s := by
  have := om_refl1 (ν:=ν) k
  unfold d206; simp only [om] at this; simp only [this,h_refl1 p]

theorem d206_refl2 {ν : ℝ} (p : 0<ν) (k : SlabWave) (s : Bool) : d206 ν (refl2 k) s=d206 ν k s := by
  have := om_refl2 (ν:=ν) k
  unfold d206; simp only [om] at this; simp only [this,h_refl2 p]

theorem d206_refl3 {ν : ℝ} (p : 0<ν) (k : SlabWave) (s : Bool) : d206 ν (refl3 k) s=d206 ν k s := by
  have := om_refl3 (ν:=ν) k
  unfold d206; simp only [om] at this; simp only [this,h_refl3 p]

/-- The symbol of `Λ`. -/
def lsym (ν : ℝ) (β : SlabGrid n M × Bool) : ℂ := (loss208 ν (gwv β.1) : ℂ)

theorem lsym_flip {ν : ℝ} (p : 0<ν) (β : SlabGrid n M × Bool) : lsym (n:=n) (M:=M) ν (flipB β)=conj (lsym ν β) := by
  simp only [lsym,flipB,Equiv.coe_fn_mk,wv_neg,Complex.conj_ofReal]
  unfold loss208
  rw [d206_refl1 p,d206_refl2 p,d206_refl3 p]

/-- **`Λ`**, the loss multiplier `λ` acting on one leg. -/
def LamM (ν : ℝ) : Matrix J J ℝ := multM (lsym (n:=n) (M:=M) ν)

theorem inner_Lam {ν : ℝ} (p : 0<ν) {j : ℕ} (Z : Ten J j) :
    inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)=∑ α,(∑ i,loss208 ν (gwv (α i).1))*‖tcoef pe Z α‖^2 := by
  rw [LamM,inner_mult (lsym_flip p)]
  refine sum_congr rfl fun α _ => ?_
  simp only [lsym,Complex.re_sum,Complex.ofReal_re]

/-- **le:lambda on tensors**: `jλ_*‖Z‖²≤⟨Z,Λ_{[j]}Z⟩≤jλ^*‖Z‖²`, `λ_*>0`. -/
theorem Lam_bounds {ν : ℝ} (p : 0<ν) :
    ∃ l₀ l₁ : ℝ,0<l₀ ∧ ∀ (n M : ℕ) [NeZero M] {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
      j*l₀*‖Z‖^2 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ∧
      inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ≤ j*l₁*‖Z‖^2 := by
  obtain ⟨x,hx,hmin⟩ := minimum_loss208 p
  obtain ⟨y,-,hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (loss_cont208 p).continuousOn
  refine ⟨loss208 ν x,loss208 ν y,hx,fun n M _ j Z => ?_⟩
  rw [inner_Lam p,tparseval pe_orth pe_compl Z,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (j:ℝ)*loss208 ν x=∑ i : Fin j,loss208 ν x := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => hmin _
  · refine sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ∑ i,loss208 ν (gwv (α i).1) ≤ ∑ i : Fin j,loss208 ν y := sum_le_sum fun i _ => hmax (Set.mem_univ _)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-! ### The tail of `d^T` -/

/-- **`|d_s^T-d_s|≤3∫_T^∞|h_t|≤18C(1+T)^{-1/6}`.** -/
theorem dT_tail {ν : ℝ} (p : 0<ν) : ∃ D : ℝ,0 ≤ D ∧ ∀ T : ℝ,0 ≤ T → ∀ k s,
    ‖dT ν T k s-d206 ν k s‖ ≤ D*(1+T)^(-(1:ℝ)/6) := by
  obtain ⟨C,hC,hd⟩ := h_decay205 p
  refine ⟨3*(C*6),by positivity,fun T hT k s => ?_⟩
  set W : ℝ → ℂ := fun t => h205 ν t k*Complex.exp (lineRate (om ν k) s*t)
  have cW : Continuous W := ((h_cont205 p).comp (Continuous.prodMk continuous_id continuous_const)).mul (by
    unfold lineRate; fun_prop)
  have tl := bare_time_tail (W:=W) (K:=C) hT (fun m => cW.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun t ht => by
      have hu : ‖Complex.exp (lineRate (om ν k) s*t)‖=1 := by
        have : lineRate (om ν k) s*t=Complex.I*((-(waveSign s*om ν k*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
        rw [this,Complex.norm_exp_I_mul_ofReal]
      simp only [W,norm_mul,hu,mul_one]; exact hd t ht k)
  have e : dT ν T k s-d206 ν k s=3*((∫ t in Ioi (0:ℝ),W t)-(∫ t in Ioc 0 T,W t)) := by
    unfold dT d206
    rw [intervalIntegral.integral_of_le hT]
    simp only [W,om]; ring
  rw [e,norm_mul]
  have : ‖(3:ℂ)‖=3 := by simp
  rw [this]
  have := tl.2
  nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 1+T by linarith) (-(1:ℝ)/6)]

/-- **The real part of `D_T` is `-Λ` up to the tail**:
`|⟨Z,(D_T)_{[j]}Z⟩+⟨Z,Λ_{[j]}Z⟩|≤jD(1+T)^{-1/6}‖Z‖²`. -/
theorem DT_Lam {ν : ℝ} (p : 0<ν) : ∃ D : ℝ,0 ≤ D ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T →
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
      |inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)| ≤
        j*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 := by
  obtain ⟨D,hD,ht⟩ := dT_tail p
  refine ⟨D,hD,fun n M _ T hT j Z => ?_⟩
  have hf : ∀ β : SlabGrid n M × Bool,dsym (n:=n) (M:=M) ν T (flipB β)=conj (dsym ν T β) := dsym_flip p T
  rw [DT_eq,inner_mult hf,inner_Lam p,← sum_add_distrib,tparseval pe_orth pe_compl Z,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  rw [← add_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖tcoef pe Z α‖),mul_comm (j:ℝ) _,mul_assoc,mul_comm _ (‖tcoef pe Z α‖^2),← mul_assoc]
  rw [mul_comm (‖tcoef pe Z α‖^2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Complex.re_sum,← sum_add_distrib]
  have hb : ∀ i,abs ((dsym (n:=n) (M:=M) ν T (α i)).re+loss208 ν (gwv (α i).1)) ≤ D*(1+T)^(-(1:ℝ)/6) := by
    intro i
    show abs ((dT ν T (gwv (α i).1) (α i).2).re+loss208 ν (gwv (α i).1)) ≤ D*(1+T)^(-(1:ℝ)/6)
    rw [← loss_both208 p (gwv (α i).1) (α i).2,← sub_eq_add_neg,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (ht T hT _ _)
  calc abs (∑ i,((dsym (n:=n) (M:=M) ν T (α i)).re+loss208 ν (gwv (α i).1)))
      ≤ ∑ i,abs ((dsym (n:=n) (M:=M) ν T (α i)).re+loss208 ν (gwv (α i).1)) := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin j,D*(1+T)^(-(1:ℝ)/6) := sum_le_sum fun i _ => hb i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- **le:gr-loc, fourth line** (before `b_0` and the choice of `T`): for any `Y` (in use
`Y=𝒫_jZ`), `|⟨Z,Y⟩+⟨Z,Λ_{[j]}Z⟩|≤‖Z‖‖Y-(D_T)_{[j]}Z‖+jD(1+T)^{-1/6}‖Z‖²`. -/
theorem gr_loc_fourth {ν : ℝ} (p : 0<ν) : ∃ D : ℝ,0 ≤ D ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T →
    ∀ {j : ℕ} (Z Y : Ten (SlabCoord (Site n M)) j),
      |inner ℝ Z Y+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)| ≤
        ‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖+j*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 := by
  obtain ⟨D,hD,h⟩ := DT_Lam p
  refine ⟨D,hD,fun n M _ T hT j Z Y => ?_⟩
  have e : inner ℝ Z Y+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)=
      inner ℝ Z (Y-cSum (DT (n:=n) (M:=M) ν T) Z)+
        (inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)) := by
    rw [inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h n M hT Z))
  exact (abs_real_inner_le_norm _ _)

end

end SlabHeat3D
