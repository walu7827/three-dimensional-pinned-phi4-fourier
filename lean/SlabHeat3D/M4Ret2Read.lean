import SlabHeat3D.M4Ret2Leg
import SlabHeat3D.M4RetWeight

/-!
# M4, le:dir-return, second line: the frozen readout as a quantized real symbol

The readout `∑_{\vec r}⟨φ_{\vec r}Y,[\frac16ρ^T_{\vec r}(-k)]Y⟩` of `ret2_pair` is the sum over
the triples of `[φ_{\vec r}]·[ρ_{\vec r}]` on leg `i`; by `fric_leg` (with the weight `1`) each is
the symmetric product `[φ_{\vec r}\,\mathrm{Re}ρ_{\vec r}]` up to `ζ` and the face band
(`ret2_read`). The symbol is continuous in `k` (`retSym_cont`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
theorem retSym_cont {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (T : ℝ)
    (s : Bool) : Continuous (retSym ν g T s) := by
  have wc : Continuous fun k : SlabWave => om ν k :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  unfold retSym
  refine continuous_const.mul (continuous_finset_sum _ fun σ _ => ?_)
  have hf : Continuous fun q : SlabWave × ℝ => hWS ν g σ q.2 q.1*Complex.exp (lineRate (om ν q.1) s*q.2) := by
    have hh : Continuous fun q : SlabWave × ℝ => hWS ν g σ q.2 q.1 :=
      (hWS_cont p w σ).comp (continuous_swap : Continuous fun q : SlabWave × ℝ => (q.2,q.1))
    refine hh.mul ?_
    unfold lineRate
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (wc.comp continuous_fst))).mul (Complex.continuous_ofReal.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=MeasureTheory.volume)
    (f:=fun k t => hWS ν g σ t k*Complex.exp (lineRate (om ν k) s*t)) hf 0 T

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem quantSymC_unit (c : ℝ → ℝ) :
    quantSymC (n:=n) (M:=M) (fun _ : Unit => c) (fun _ _ _ => 1)=posJ c := by
  have h : polMat (n:=n) (M:=M) (sampleSym fun _ _ => 1)=1 := by
    rw [← polMat_one']; congr 1
  simp only [quantSymC,Finset.univ_unique,Finset.sum_singleton,h,Matrix.mul_one,Matrix.one_mul,← two_smul ℝ (posJ c),
    smul_smul]
  norm_num

theorem faceBand_mono {R R' : ℕ} (h : R ≤ R') (y : J → ℝ) :
    bil (faceBand (n:=n) (M:=M) R) y y ≤ bil (faceBand (n:=n) (M:=M) R') y y := by
  rw [faceBand_bil,faceBand_bil]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | positivity

theorem prod3_lip {f g h : ℝ → ℝ} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|f x-f y| ≤ L*|x-y|)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g x-g y| ≤ L*|x-y|)
    (hh : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|h x-h y| ≤ L*|x-y|)
    (bf : ∀ x ∈ Set.Icc (0:ℝ) 1,|f x| ≤ G) (bg : ∀ x ∈ Set.Icc (0:ℝ) 1,|g x| ≤ G)
    (bh : ∀ x ∈ Set.Icc (0:ℝ) 1,|h x| ≤ G) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|f x*g x*h x-f y*g y*h y| ≤ (3*G^2*L)*|x-y| := by
  intro x hx y hy
  have e : f x*g x*h x-f y*g y*h y=(f x-f y)*g x*h x+f y*(g x-g y)*h x+f y*g y*(h x-h y) := by ring
  rw [e]
  have d : 0 ≤ L*|x-y| := by positivity
  have a1 : |(f x-f y)*g x*h x| ≤ (L*|x-y|)*G*G := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hf x hx y hy) (bg x hx) (abs_nonneg _) d) (bh x hx) (abs_nonneg _) (by positivity)
  have a2 : |f y*(g x-g y)*h x| ≤ G*(L*|x-y|)*G := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (bf y hy) (hg x hx y hy) (abs_nonneg _) hG) (bh x hx) (abs_nonneg _) (by positivity)
  have a3 : |f y*g y*(h x-h y)| ≤ G*G*(L*|x-y|) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (bf y hy) (bg y hy) (abs_nonneg _) hG) (hh x hx y hy) (abs_nonneg _) (by positivity)
  calc _ ≤ |(f x-f y)*g x*h x|+|f y*(g x-g y)*h x|+|f y*g y*(h x-h y)| := abs_add_three _ _ _
    _ ≤ _ := by nlinarith

/-- **A one-leg vector bound lifts to tensors** through the fibres. -/
theorem fibre_lift (X X' : Matrix J J ℝ) {ζ C : ℝ} {R : ℕ}
    (h : ∀ v : J → ℝ,|bil X v v-bil X' v v| ≤ ζ*∑ x,v x^2+C*bil (faceBand (n:=n) (M:=M) R) v v)
    {j : ℕ} (i : Fin j) (Y : Ten J j) :
    |inner ℝ (legOp X i Y) Y-inner ℝ (legOp X' i Y) Y| ≤ ζ*‖Y‖^2+C*inner ℝ (legOp (faceBand R) i Y) Y := by
  rw [inner_legOp_fibre,inner_legOp_fibre,inner_legOp_fibre,norm_sq_fibre i,← sum_sub_distrib,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ _ => ?_)
  have := h (fibre i Y ρ)
  simpa only [bil] using this

/-- **The frozen readout as a quantized real symbol**, one leg. -/
theorem ret2_read {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Bool → SlabWave → ℝ) {L G Gw : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hg : ∀ r s k,g r (!s) (-k)=g r s k) (T : ℝ)
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ (φ : ι → ℝ → ℝ),
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) → ∀ n ≥ N,∀ M (_ : NeZero M) {j : ℕ} (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j),
      |∑ r : Fin 3 → ι,inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
          (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν (fun l => g (r l)) T s (-k))) i Y)-
        ∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ s k => 1*((1/6)*retSym ν (fun l => g (r l)) T s (-k)).re)) i Y) Y| ≤
        ζ*‖Y‖^2+C*inner ℝ (legOp (faceBand R) i Y) Y := by
  classical
  set m : ℝ := (Fintype.card (Fin 3 → ι):ℝ)
  set ζ' := ζ/(m+1)
  have hζ' : 0<ζ' := by positivity
  set ρ : (Fin 3 → ι) → Bool → SlabWave → ℂ := fun r s k => (1/6)*retSym ν (fun l => g (r l)) T s (-k)
  have hρc : ∀ r s,Continuous (ρ r s) := fun r s =>
    continuous_const.mul ((retSym_cont p (w r) T s).comp continuous_neg)
  have hρf : ∀ r s k,ρ r (!s) (-k)=conj (ρ r s k) := by
    intro r s k
    simp only [ρ]
    rw [EulerSum.retSym_flip (fun l s k => hg (r l) s k) T s (-(-k)),neg_neg,map_mul]
    congr 1
    rw [show (1/6:ℂ)=((1/6:ℝ):ℂ) by push_cast; ring,Complex.conj_ofReal]
  have hF := fun r : Fin 3 → ι => fric_leg (ι:=Unit) (L:=3*G^2*L) (G:=G^3) (B:=1) (by positivity) (by positivity)
    zero_le_one (ρ r) (hρc r) (hρf r) hζ'
  choose R N C hC hF using hF
  refine ⟨univ.sup R,univ.sup N,∑ r,C r,sum_nonneg fun r _ => hC r,?_⟩
  intro φ hφ hφb n hn M _ j i Y
  rw [← sum_sub_distrib,show ζ=m*ζ'+ζ'*1 by
    have hm1 : m+1 ≠ 0 := by positivity
    simp only [ζ']; field_simp]
  have hY : 0 ≤ inner ℝ (legOp (faceBand (n:=n) (M:=M) (univ.sup R)) i Y) Y :=
    inner_legOp_nonneg _ i (fun v => by
      have := faceBand_bil (n:=n) (M:=M) (univ.sup R) v
      simp only [bil] at this; rw [this]; exact sum_nonneg fun x _ => by split_ifs <;> positivity) Y
  have key : ∀ r : Fin 3 → ι,|inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
      (legOp (polMat (sampleC (n:=n) (M:=M) (ρ r))) i Y)-inner ℝ (legOp (quantSymC (n:=n) (M:=M)
        (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => 1*(ρ r s k).re)) i Y) Y| ≤
      ζ'*‖Y‖^2+C r*inner ℝ (legOp (faceBand (univ.sup R)) i Y) Y := by
    intro r
    have e : inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
        (legOp (polMat (sampleC (n:=n) (M:=M) (ρ r))) i Y)=
        inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ _ _ => 1)*polMat (sampleC (n:=n) (M:=M) (ρ r))) i Y) Y := by
      rw [quantSymC_unit,inner_legOp,posJ_tr,← legOp_mul,ContinuousLinearMap.comp_apply,real_inner_comm]
    rw [e]
    refine fibre_lift _ _ (fun v => ?_) i Y
    have h1 := hF r (fun _ => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
      (fun _ => prod3_lip hL hG (hφ (r 0)) (hφ (r 1)) (hφ (r 2)) (hφb (r 0)) (hφb (r 1)) (hφb (r 2)))
      (fun _ x hx => by
        rw [abs_mul,abs_mul]
        calc _ ≤ G*G*G := mul_le_mul (mul_le_mul (hφb (r 0) x hx) (hφb (r 1) x hx) (abs_nonneg _) hG)
              (hφb (r 2) x hx) (abs_nonneg _) (by positivity)
          _ = G^3 := by ring)
      (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => by norm_num) n
      (le_trans (Finset.le_sup (f:=N) (mem_univ r)) hn) M ‹_› v
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (faceBand_mono (Finset.le_sup (f:=R) (mem_univ r)) v)
      (hC r)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => key r).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  have : 0 ≤ ζ'*1*‖Y‖^2 := by positivity
  nlinarith

/-- The limit readout symbol `\frac16\mathrm{Re}\,\mathcal J`, with the momentum reflected on the
`false` sheet as in the readout `ρ(-k)`. -/
def jLim (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (s : Bool) (k : SlabWave) : ℝ :=
  (1/6)*(JS ν g (if s then k else -k)).re

theorem retSym_re_tail {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G)
    (hg : ∀ l s k,g l (!s) (-k)=g l s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ T : ℝ,0 ≤ T → ∀ s k,|1*((1/6)*retSym ν g T s (-k)).re-jLim ν g s k| ≤ D*(1+T)^(-(1:ℝ)/6) := by
  obtain ⟨D,hD,h⟩ := retSym_tail p w
  refine ⟨D/6,by positivity,fun T hT s k => ?_⟩
  have e6 : ∀ z : ℂ,((1/6:ℂ)*z).re=(1/6)*z.re := fun z => by
    rw [show (1/6:ℂ)=((1/6:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul]
  cases s with
  | false =>
    simp only [jLim,one_mul,e6,Bool.false_eq_true,if_false]
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/6)]
    have := h T hT (-k); nlinarith [abs_nonneg ((retSym ν g T false (-k)).re-(JS ν g (-k)).re)]
  | true =>
    have hf := EulerSum.retSym_flip (ν:=ν) hg T false (-k)
    simp only [Bool.not_false,neg_neg] at hf
    simp only [jLim,one_mul,e6,if_true,hf,Complex.conj_re]
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/6)]
    have := h T hT k; nlinarith [abs_nonneg ((retSym ν g T false k).re-(JS ν g k).re)]

set_option maxHeartbeats 1000000 in
/-- **The `T`-tail of the readout**: the truncated real symbol against `\frac16\mathrm{Re}\,\mathcal J`,
summed over the triples, at the rate `(1+T)^{-1/6}` of `retSym_tail`. -/
theorem ret2_tail {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι]
    (g : ι → Bool → SlabWave → ℝ) {G Gw : ℝ} (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ (φ : ι → ℝ → ℝ),(∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) → ∀ T : ℝ,0 ≤ T → ∀ n M (_ : NeZero M) {j : ℕ} (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j),
      |∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ s k => 1*((1/6)*retSym ν (fun l => g (r l)) T s (-k)).re)) i Y) Y-
        ∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y| ≤ D*(1+T)^(-(1:ℝ)/6)*‖Y‖^2 := by
  have hD := fun r : Fin 3 → ι => retSym_re_tail p (w r) (fun l s k => hg (r l) s k)
  choose D hD0 hD using hD
  refine ⟨∑ r,(D r/2)*(1+(G^3)^2),sum_nonneg fun r _ => by have := hD0 r; positivity,fun φ hφb T hT n M _ j i Y => ?_⟩
  have hT6 : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  rw [← sum_sub_distrib,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  have hb : ∀ x ∈ Set.Icc (0:ℝ) 1,|φ (r 0) x*φ (r 1) x*φ (r 2) x| ≤ G^3 := fun x hx => by
    rw [abs_mul,abs_mul]
    calc _ ≤ G*G*G := mul_le_mul (mul_le_mul (hφb (r 0) x hx) (hφb (r 1) x hx) (abs_nonneg _) hG)
          (hφb (r 2) x hx) (abs_nonneg _) (by positivity)
      _ = G^3 := by ring
  set Φ : Unit → ℝ → ℝ := fun _ x => φ (r 0) x*φ (r 1) x*φ (r 2) x with hΦ
  set A : Unit → Bool → SlabWave → ℝ := fun _ s k => 1*((1/6)*retSym ν (fun l => g (r l)) T s (-k)).re with hA
  set B : Unit → Bool → SlabWave → ℝ := fun _ s k => jLim ν (fun l => g (r l)) s k with hB
  have hAB : ∀ (u : Unit) s k,|(fun u s k => A u s k-B u s k) u s k| ≤ D r*(1+T)^(-(1:ℝ)/6) :=
    fun _ s k => hD r T hT s k
  have hv : ∀ v : SlabCoord (Site n M) → ℝ,|bil (quantSymC (n:=n) (M:=M) Φ A) v v-bil (quantSymC (n:=n) (M:=M) Φ B) v v| ≤
      (D r/2)*(1+(G^3)^2)*(1+T)^(-(1:ℝ)/6)*∑ x,v x^2+0*bil (faceBand (n:=n) (M:=M) 0) v v := by
    intro v
    rw [← bil_sub,quantSymC_sub,zero_mul,add_zero]
    have k := quantSymC_bil_le (n:=n) (M:=M) Φ (fun _ => hb) (fun u s k => A u s k-B u s k)
      (b:=D r*(1+T)^(-(1:ℝ)/6)) (by have := hD0 r; positivity) hAB v
    rw [Fintype.card_unit,Nat.cast_one,one_mul] at k
    calc _ ≤ _ := k
      _ = _ := by ring
  have := fibre_lift _ _ hv i Y
  rw [zero_mul,add_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end
end SlabHeat3D
