import SlabHeat3D.M4RetLeg3
import SlabHeat3D.M4RetPer
import SlabHeat3D.M4RetWSym
import SlabHeat3D.M4NewestZero

/-!
# M4, le:dir-return: the cut three-link periodic return and its polarization diagonal

`C_3^T=∫_0^TK_3(t)P(t)^Tdt` with the three weighted periodic legs acts within the polarization
pair of `k` by `\bar e_s(1)e_{s'}(1)∫_0^TT_t(k)e^{-iλ_{k,s'}t}dt` (`cut3_act`). On the polarization
diagonal this is `\frac16ρ^T_s(-k)`, `ρ^T` the cut weighted symbol `retSym`, up to
`\frac12T·r(T)`, `r` the sampled three-link rate (`cut3_diag`).
-/

namespace SlabHeat3D
open Finset MeasureTheory Matrix EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- Entrywise continuity in time. -/
def MCont {α β : Type*} (A : ℝ → Matrix α β ℝ) : Prop := ∀ x y,Continuous fun t => A t x y

theorem mcont_mul {α β γ : Type*} [Fintype β] {A : ℝ → Matrix α β ℝ} {B : ℝ → Matrix β γ ℝ}
    (hA : MCont A) (hB : MCont B) : MCont fun t => A t*B t := fun x y => by
  simp only [Matrix.mul_apply]; exact continuous_finset_sum _ fun z _ => (hA x z).mul (hB z y)

theorem mcont_const {α β : Type*} (A : Matrix α β ℝ) : MCont fun _ => A := fun _ _ => continuous_const

theorem mcont_tr {α β : Type*} {A : ℝ → Matrix α β ℝ} (hA : MCont A) : MCont fun t => (A t)ᵀ :=
  fun x y => hA y x

theorem mcont_had {α β : Type*} {A B : ℝ → Matrix α β ℝ} (hA : MCont A) (hB : MCont B) :
    MCont fun t => A t ⊙ B t := fun x y => (hA x y).mul (hB x y)

theorem perMat_mcont (ν : ℝ) : MCont fun t => perMat ν n M t := fun b c =>
  (flowMat_cont (perGen ν n M) b c).congr fun t => by simp [flowMat,perMat]

/-- **Integrating an eigenbasis action.** -/
theorem actL_int {B : Type} [Fintype B] {e : B → J → ℂ} {A : ℝ → Matrix J J ℝ} {S : ℝ → B → B → ℂ}
    (hA : MCont A) (hS : ∀ β β',Continuous fun t => S t β β') (h : ∀ t,ActL e (A t) (S t)) (T : ℝ) :
    ActL e (fun x y => ∫ t in (0)..T,A t x y) fun β β' => ∫ t in (0)..T,S t β β' := by
  intro β y
  have e1 : ∀ x,conj (e β x)*((∫ t in (0)..T,A t x y : ℝ):ℂ)=∫ t in (0)..T,conj (e β x)*(A t x y:ℂ) := by
    intro x; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  simp only [e1]
  rw [← intervalIntegral.integral_finset_sum (f:=fun x t => conj (e β x)*(A t x y:ℂ)) fun x _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp (hA x y))).intervalIntegrable _ _]
  rw [intervalIntegral.integral_congr (g:=fun t => ∑ β',S t β β'*conj (e β' y)) fun t _ => h t β y]
  rw [intervalIntegral.integral_finset_sum (f:=fun β' t => S t β β'*conj (e β' y))
    fun β' _ => ((hS β β').mul continuous_const).intervalIntegrable _ _]
  exact sum_congr rfl fun β' _ => by rw [intervalIntegral.integral_mul_const]

/-! ### The cut three-link return -/

variable {ν : ℝ}

theorem legE_mcont (g : Bool → SlabWave → ℂ) : MCont fun t => legE (n:=n) (M:=M) ν g t :=
  mcont_mul (mcont_const _) (perMat_mcont ν)

theorem retM3_mcont (g : Fin 3 → Bool → SlabWave → ℂ) :
    MCont fun t => retM3 (bareRoot ν n M)⁻¹ (fun l => legE (n:=n) (M:=M) ν (g l) t) (perMat ν n M t) := by
  have hl : ∀ l,MCont fun t => lineM (bareRoot ν n M)⁻¹ (legE (n:=n) (M:=M) ν (g l) t) := fun l =>
    mcont_mul (mcont_mul (mcont_const _) (legE_mcont (g l))) (mcont_const _)
  refine mcont_mul (mcont_mul (mcont_mul (mcont_const _) ?_) (mcont_const _)) (mcont_tr (perMat_mcont ν))
  exact mcont_had (mcont_had (hl 0) (hl 1)) (hl 2)

/-- The cut three-link return `∫_0^TK_3(t)P(t)^Tdt`. -/
def cut3 (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℂ) (T : ℝ) : Matrix J J ℝ := fun x y =>
  ∫ t in (0)..T,retM3 (bareRoot ν n M)⁻¹ (fun l => legE (n:=n) (M:=M) ν (g l) t) (perMat ν n M t) x y

/-- Its scalar symbol `∫_0^TT_t(k)e^{-iλ_{k,s'}t}dt`. -/
def sym3 (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℂ) (T : ℝ) (k : SlabGrid n M) (s' : Bool) : ℂ :=
  ∫ t in (0)..T,triG ν (fun l => legMu ν (g l) t) k*Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν (k,s')*t))

theorem triG_cont (g : Fin 3 → Bool → SlabWave → ℂ) (k : SlabGrid n M) :
    Continuous fun t => triG ν (fun l => legMu ν (g l) t) k := by
  simp only [triG,gl,legMu]
  fun_prop

/-- **The cut three-link return acts within the polarization pair of `k`.** -/
theorem cut3_act (hν : 0<ν) {g : Fin 3 → Bool → SlabWave → ℂ} (hg : ∀ l s k,g l (!s) (-k)=conj (g l s k))
    (T : ℝ) :
    ActL pe (cut3 (n:=n) (M:=M) ν g T) fun β β' =>
      if β'.1=β.1 then conj (energyPolar β.2 true)*energyPolar β'.2 true*sym3 ν g T β.1 β'.2 else 0 := by
  have h := actL_int (retM3_mcont (n:=n) (M:=M) (ν:=ν) g) (S:=fun t β β' =>
      (if β'.1=β.1 then triG ν (fun l => legMu ν (g l) t) β.1*conj (energyPolar β.2 true)*energyPolar β'.2 true else 0)*
        Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν β'*t)))
    (fun β β' => by
      dsimp only
      split_ifs
      · exact (((triG_cont g β.1).mul continuous_const).mul continuous_const).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
      · simp only [zero_mul]; exact continuous_const)
    (fun t => retM3_act hν (fun l => legE_left hν (hg l) t) t) T
  intro β y
  rw [show cut3 (n:=n) (M:=M) ν g T=fun x y => ∫ t in (0)..T,retM3 (bareRoot ν n M)⁻¹
    (fun l => legE (n:=n) (M:=M) ν (g l) t) (perMat ν n M t) x y from rfl,h β y]
  refine sum_congr rfl fun β' _ => ?_
  congr 1
  dsimp only
  split_ifs with hb
  · rw [sym3,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show β'=(β.1,β'.2) from (by rw [← hb])]
    ring
  · simp

/-! ### The polarization diagonal against the cut weighted symbol -/

theorem polar_diag (s : Bool) : conj (energyPolar s true)*energyPolar s true=1/2 := by
  rw [polar_tt]; cases s <;> simp [waveSign]

theorem lam_rate (k : SlabGrid n M) (s : Bool) (t : ℝ) :
    Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν (k,s)*t))=Complex.exp (lineRate (om ν (gwv k)) s*t) := by
  congr 1; simp only [lam,lineRate,om]; rw [show gridPoint 0 k=((0:ℝ),gwv k) from rfl]; push_cast; ring

theorem norm_lam_exp (k : SlabGrid n M) (s : Bool) (t : ℝ) :
    ‖Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν (k,s)*t))‖=1 := by
  rw [show -(Complex.I*lam (n:=n) (M:=M) ν (k,s)*t)=((-(lam (n:=n) (M:=M) ν (k,s)*t):ℝ):ℂ)*Complex.I by
    push_cast; ring,Complex.norm_exp_ofReal_mul_I]

/-- The sampled three-link rate at time `t`. -/
def rate3 (ν G Lg t : ℝ) (N : ℕ) : ℝ :=
  (1/6)*(2*(3*(G*(6*(|t|/ν^2+2/ν^3)/ν)+Lg*(1/ν^2))*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(3*(G*(1/ν^2)))^2))

theorem rate3_mono (p : 0<ν) {G Lg : ℝ} (hG : 0 ≤ G) {t T : ℝ} (h : |t| ≤ T) (N : ℕ) :
    rate3 ν G Lg t N ≤ rate3 ν G Lg T N := by
  unfold rate3
  have : G*(6*(|t|/ν^2+2/ν^3)/ν) ≤ G*(6*(T/ν^2+2/ν^3)/ν) := by gcongr
  have q0 : 0 ≤ (12/((N:ℝ)+1))^(1/4:ℝ) := by positivity
  have R0 : 0 ≤ (4*(3*(G*(1/ν^2)))^2) := by positivity
  rw [abs_of_nonneg ((abs_nonneg t).trans h)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) q0) R0]

set_option maxHeartbeats 2000000 in
/-- **The polarization diagonal of the cut three-link return is `\frac16ρ^T_s(-k)`**, up to
`\frac12T·r(T)`, for real weights bounded by `G`, `1/4`-Hölder with `L_g`. -/
theorem cut3_diag (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G Lg : ℝ} (w : WtOK ν g G) (hLg : 0 ≤ Lg)
    (hL : ∀ l b x y,|g l b x-g l b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1)
    (hM : 2*N<M) (k : SlabGrid n M) (s : Bool) :
    ‖conj (energyPolar s true)*energyPolar s true*sym3 ν (fun l b => rcw (g l b)) T k s-
        (1/6)*retSym ν g T s (-gwv k)‖ ≤ (1/2)*(T*rate3 ν G Lg T N) := by
  have hG := w.nonneg
  have hc : ∀ l b,Continuous (rcw (g l b)) := fun l b => rcw_cont (w.cont l b)
  have hb : ∀ l b k,‖rcw (g l b) k‖ ≤ G := fun l b => rcw_bound (w.bound l b)
  have hH : ∀ l b x y,‖rcw (g l b) x-rcw (g l b) y‖ ≤ Lg*(ch3 x y)^(1/4:ℝ) := fun l b x y => by
    simp only [rcw]; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hL l b x y
  have hom : om ν (-gwv k)=om ν (gwv k) := by
    simp only [om]
    rw [← gwv_neg,show ((0:ℝ),gwv (-k))=gridPoint 0 (-k) from rfl,bare_grid_reverse,reverse_frequency]
    rfl
  set X : ℝ → ℂ := fun t => (1/8)*∑ σ : Bool × Bool × Bool,
    triSum (slink ν σ.1 (rcw (g 0 σ.1)) t) (slink ν σ.2.1 (rcw (g 1 σ.2.1)) t)
      (slink ν σ.2.2 (rcw (g 2 σ.2.2)) t) (-gwv k)
  have Xc : Continuous X := by
    refine continuous_const.mul (continuous_finset_sum _ fun σ _ => ?_)
    exact (hWS_cont p w σ).comp (Continuous.prodMk continuous_id continuous_const)
  have ce : Continuous fun t : ℝ => Complex.exp (lineRate (om ν (gwv k)) s*t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hi : ∀ σ,IntervalIntegrable (fun t => hWS ν g σ t (-gwv k)*Complex.exp (lineRate (om ν (gwv k)) s*t))
      volume 0 T := fun σ =>
    (((hWS_cont p w σ).comp (Continuous.prodMk continuous_id continuous_const)).mul ce).intervalIntegrable _ _
  have eR : (1/6)*retSym ν g T s (-gwv k)=(1/2)*∫ t in (0)..T,X t*Complex.exp (lineRate (om ν (gwv k)) s*t) := by
    have e2 : ∫ t in (0)..T,X t*Complex.exp (lineRate (om ν (gwv k)) s*t)=
        (1/8)*∑ σ : Bool × Bool × Bool,∫ t in (0)..T,hWS ν g σ t (-gwv k)*Complex.exp (lineRate (om ν (gwv k)) s*t) := by
      rw [← intervalIntegral.integral_finset_sum
        (f:=fun σ t => hWS ν g σ t (-gwv k)*Complex.exp (lineRate (om ν (gwv k)) s*t)) fun σ _ => hi σ,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [X,hWS,EulerSum.hT,mul_assoc,sum_mul]
    rw [e2,retSym,hom]
    ring
  rw [polar_diag,eR,sym3]
  simp only [lam_rate]
  rw [← mul_sub,← intervalIntegral.integral_sub
    (f:=fun t => triG ν (fun l => legMu ν (fun b => rcw (g l b)) t) k*Complex.exp (lineRate (om ν (gwv k)) s*t))
    (g:=fun t => X t*Complex.exp (lineRate (om ν (gwv k)) s*t))
    (((triG_cont _ k).mul ce).intervalIntegrable _ _) ((Xc.mul ce).intervalIntegrable _ _),
    norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have bd : ∀ t ∈ Set.uIoc 0 T,‖triG ν (fun l => legMu ν (fun b => rcw (g l b)) t) k*Complex.exp (lineRate (om ν (gwv k)) s*t)-
      X t*Complex.exp (lineRate (om ν (gwv k)) s*t)‖ ≤ rate3 ν G Lg T N := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    rw [← sub_mul,norm_mul,← lam_rate,norm_lam_exp,mul_one]
    refine (legTri_rate p hG hLg hc hb hH t hn hM k).trans ?_
    exact rate3_mono p hG (by rw [abs_of_pos ht.1]; exact ht.2) N
  have := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [sub_zero,abs_of_nonneg hT] at this
  linarith

end
end SlabHeat3D
