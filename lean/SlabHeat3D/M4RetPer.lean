import SlabHeat3D.M4GrLoc
import SlabHeat3D.M4RetLeg
import SlabHeat3D.M4QSample

/-!
# M4, le:gr-loc: the periodic return on the eigenbasis

On the torus, `K_{per}(t)P(t)^*` acts on the left eigenbasis `\bar e_{k,s}` within the
polarization pair of `k`:
`∑_x\bar e_{k,s}(x)(K P^*)(x,y)=c_t(-k)\bar e_s(1)∑_{s'}e_{s'}(1)e^{-iλ_{k,s'}t}\bar e_{k,s'}(y)`,
`c_t` the sampled cube symbol `gridCube205`. The coefficient form on tensors is `tcoef_act`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

section general
variable {B : Type} [Fintype B] [DecidableEq B]

/-- Left action on a basis through a matrix symbol `S`. -/
def ActL (e : B → J → ℂ) (A : Matrix J J ℝ) (S : B → B → ℂ) : Prop :=
  ∀ β y,∑ x,conj (e β x)*(A x y:ℂ)=∑ β',S β β'*conj (e β' y)

theorem actL_mul {e : B → J → ℂ} {A A' : Matrix J J ℝ} {S : B → B → ℂ} {μ : B → ℂ}
    (hA : ActL e A S) (hA' : LeftEig e A' μ) : ActL e (A*A') fun β β' => S β β'*μ β' := by
  intro β y
  have e1 : ∑ x,conj (e β x)*((A*A') x y:ℂ)=∑ z,(∑ x,conj (e β x)*(A x z:ℂ))*(A' z y:ℂ) := by
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  rw [e1]
  simp only [hA β,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun β' _ => ?_
  rw [mul_assoc,← hA' β' y,mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem tcoef_act {e : B → J → ℂ} {A : Matrix J J ℝ} {S : B → B → ℂ} (hA : ActL e A S) {j : ℕ} (m : Fin j)
    (Z : Ten J j) (α : Fin j → B) : tcoef e (legOp A m Z) α=∑ β',S (α m) β'*tcoef e Z (Function.update α m β') := by
  conv_lhs => rw [← sp_eta m α]
  simp only [tcoef,legOp_apply]
  rw [sum_sp m]
  simp only [sp_self,update_sp,prodVec_sp,map_mul]
  set E' := prodVec e (fun m_1 : {m' // m' ≠ m} => α m_1)
  have l1 : ∑ x,∑ ρ,conj (e (α m) x)*conj (E' ρ)*((∑ s,A x s*Z.ofLp (sp m s ρ) : ℝ) : ℂ)=
      ∑ ρ,∑ s,(∑ x,conj (e (α m) x)*(A x s:ℂ))*(conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ)) := by
    push_cast
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [l1]
  simp only [hA (α m),sum_mul]
  have r : ∀ β',∑ t,conj (prodVec e (Function.update α m β') t)*(Z.ofLp t:ℂ)=
      ∑ s,∑ ρ,conj (e β' s)*conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ) := by
    intro β'
    conv_lhs => rw [← sp_eta m α,update_sp]
    rw [sum_sp m]
    simp only [prodVec_sp,map_mul]
    rfl
  simp only [r]
  simp only [mul_sum]
  have h1 : ∀ ρ,∑ s,∑ β',S (α m) β'*conj (e β' s)*(conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ))=
      ∑ β',∑ s,S (α m) β'*conj (e β' s)*(conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ)) := fun ρ => sum_comm
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun β' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun ρ _ => by ring

end general

/-! ### The periodic cut on the eigenbasis -/

/-- The coefficient `⟨e_β,w⟩`. -/
def pcoef (w : J → ℂ) (β : SlabGrid n M × Bool) : ℂ := ∑ x,conj (pe β x)*w x

theorem pcoef_grid (w : J → ℂ) (β : SlabGrid n M × Bool) :
    pcoef w β=conj (vc n M)*∑ i,conj (energyPolar β.2 i)*gridPair w (-β.1) i := by
  simp only [pcoef,Fintype.sum_sum_type,pe,Sum.elim_inl,Sum.elim_inr,map_mul,Fintype.sum_bool,
    gridPair,gridTransform,energyIndex,slab_char_conj,bare_char_reverse,if_true,Bool.false_eq_true,
    if_false]
  rw [add_comm,mul_add]
  congr 1 <;> simp only [mul_sum] <;> exact sum_congr rfl fun x _ => by ring

theorem vc_ne : vc n M ≠ 0 := by
  have h : (0:ℝ)<slabVolume n M := by
    have : (0:ℝ)<M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
    unfold slabVolume area; positivity
  simp only [vc,ne_eq,Complex.ofReal_eq_zero,inv_eq_zero]
  exact (Real.sqrt_pos.2 h).ne'

theorem grid_pcoef (w : J → ℂ) (k : SlabGrid n M) (j : Bool) :
    gridPair w (-k) j=(conj (vc n M))⁻¹*∑ s',energyPolar s' j*pcoef w (k,s') := by
  have hv : conj (vc n M) ≠ 0 := by simpa using (vc_ne (n:=n) (M:=M))
  simp only [pcoef_grid,mul_sum]
  have e : ∀ s',energyPolar s' j*(conj (vc n M)*∑ i,conj (energyPolar s' i)*gridPair w (-k) i)=
      conj (vc n M)*∑ i,(energyPolar s' j*conj (energyPolar s' i))*gridPair w (-k) i := by
    intro s'; rw [mul_sum,mul_sum,mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [e,← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul,polar_pair,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  field_simp

/-- The `2×2` polarization symbol of the periodic cut. -/
def cutSym (ν T : ℝ) (k : SlabGrid n M) (s s' : Bool) : ℂ :=
  ∑ i,∑ j,conj (energyPolar s i)*finiteSymbol205 ν T (-k) i j*energyPolar s' j

theorem cut_pcoef {ν : ℝ} (hν : 0<ν) (T : ℝ) (v : J → ℂ) (k : SlabGrid n M) (s : Bool) :
    pcoef (complexStiffness (periodicCut205 ν T) *ᵥ v) (k,s)=∑ s',cutSym ν T k s s'*pcoef v (k,s') := by
  have hv : conj (vc n M) ≠ 0 := by simpa using (vc_ne (n:=n) (M:=M))
  rw [pcoef_grid]
  simp only [finite_action205 hν,grid_pcoef,cutSym]
  simp only [Fintype.sum_bool]
  field_simp
  ring

theorem pcoef_single (y : J) (β : SlabGrid n M × Bool) :
    pcoef (Pi.single y (1:ℂ)) β=conj (pe β y) := by
  simp [pcoef,Pi.single_apply]

/-- **The periodic cut acts on the eigenbasis within the polarization pair of `k`.** -/
theorem cut_act {ν : ℝ} (hν : 0<ν) (T : ℝ) :
    ActL pe (periodicCut205 ν T) fun β β' => if β'.1=β.1 then cutSym (n:=n) (M:=M) ν T β.1 β.2 β'.2 else 0 := by
  intro β y
  have e : ∑ x,conj (pe β x)*(periodicCut205 ν T x y:ℂ)=
      pcoef (complexStiffness (periodicCut205 ν T) *ᵥ Pi.single y (1:ℂ)) β := by
    simp [pcoef,complexStiffness,mulVec,dotProduct,Pi.single_apply]
  rw [e,← Prod.mk.eta (p:=β),cut_pcoef hν,Fintype.sum_prod_type,
    Finset.sum_eq_single β.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp [pcoef_single]

/-! ### The explicit polarization symbol -/

theorem ret_pol {ν : ℝ} (hν : 0<ν) (t : ℝ) (k : SlabGrid n M) (s' : Bool) :
    ∑ j,finiteReturn205 ν t (-k) j*energyPolar s' j=
      gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s'*t)*energyPolar s' true := by
  simp only [finiteReturn205,gridCube_neg hν,barePolarFlow,polarSymbol,bare_grid_reverse,
    reverse_frequency]
  have e : ∀ j,gridCube205 ν t k*(∑ r,Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) r*t)*
      energyPolar r true*conj (energyPolar r j))*energyPolar s' j=
      ∑ r,gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) r*t)*
      energyPolar r true*(conj (energyPolar r j)*energyPolar s' j) := by
    intro j; rw [mul_sum,sum_mul]; exact sum_congr rfl fun r _ => by ring
  simp only [e]
  rw [sum_comm]
  simp only [← mul_sum,polar_inner,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true]

theorem cutSym_eq {ν : ℝ} (hν : 0<ν) (T : ℝ) (k : SlabGrid n M) (s s' : Bool) :
    cutSym ν T k s s'=6*(conj (energyPolar s false)*energyPolar s' true)*
        ((bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*gridCube205 ν 0 k)-
      6*(conj (energyPolar s true)*energyPolar s' true)*
        ∫ t in Icc (0:ℝ) T,gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s'*t) := by
  have hi : ∀ j,IntegrableOn (fun t => finiteReturn205 ν t (-k) j) (Icc (0:ℝ) T) :=
    fun j => (finite_cont205 hν (-k) j).integrableOn_Icc
  have h1 : ∑ j,(∫ t in Icc (0:ℝ) T,finiteReturn205 ν t (-k) j)*energyPolar s' j=
      (∫ t in Icc (0:ℝ) T,gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s'*t))*
        energyPolar s' true := by
    simp only [← integral_mul_const]
    rw [← integral_finset_sum _ (fun j _ => (hi j).mul_const _)]
    simp only [ret_pol hν,integral_mul_const]
  have hw : bareFrequency ν (gridPoint 0 (-k))=bareFrequency ν (gridPoint 0 k) := by
    rw [bare_grid_reverse,reverse_frequency]
  simp only [cutSym,finiteSymbol205,of_apply,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,
    gridCube_neg hν,hw]
  have h1' := h1
  simp only [Fintype.sum_bool] at h1'
  linear_combination (-6*conj (energyPolar s true))*h1'

theorem polar_ft (s s' : Bool) :
    conj (energyPolar s false)*energyPolar s' true=-Complex.I*(waveSign s':ℂ)/2 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt 2:ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  cases s <;> cases s' <;> simp [energyPolar,waveSign] <;> field_simp <;> (try simp only [Complex.I_sq]) <;> first | linear_combination -e | linear_combination e

theorem polar_tt (s s' : Bool) :
    conj (energyPolar s true)*energyPolar s' true=(waveSign s:ℂ)*waveSign s'/2 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt 2:ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  cases s <;> cases s' <;> simp [energyPolar,waveSign] <;> field_simp <;> (try simp only [Complex.I_sq]) <;> first | linear_combination -e | linear_combination e

/-! ### The polarization diagonal against `D_T` -/

theorem cube_cont {ν : ℝ} (p : 0<ν) (k : SlabGrid n M) : Continuous (fun t => gridCube205 ν t k) := by
  unfold gridCube205 bareGridLine
  have c (l : SlabGrid n M) : Continuous (fun t => link205 ν t (gridPoint 0 l)) :=
    (link_cont205 p).curry_left (y:=(gridPoint 0 l).2)
  apply continuous_finset_sum
  intro z _
  apply continuous_const.mul
  apply Continuous.pow
  apply Continuous.div_const
  exact continuous_finset_sum _ (fun l _ => continuous_const.mul (c l))

/-- The rate of `cube_rate`. -/
def cubeErr (ν t : ℝ) (N : ℕ) : ℝ := 2*(6*(|t|/ν^2+2/ν^3)/ν*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(1/ν^2)^2)

theorem cubeErr_mono {ν : ℝ} (p : 0<ν) {t T : ℝ} (h : |t| ≤ T) (N : ℕ) : cubeErr ν t N ≤ cubeErr ν T N := by
  unfold cubeErr
  have : |t|/ν^2 ≤ |T|/ν^2 := div_le_div_of_nonneg_right (h.trans (le_abs_self T)) (by positivity)
  gcongr

theorem cutSym_diag {ν : ℝ} (hν : 0<ν) (T : ℝ) (k : SlabGrid n M) (s : Bool) :
    cutSym ν T k s s=-3*Complex.I*(waveSign s:ℂ)*gridCube205 ν 0 k/(bareFrequency ν (gridPoint 0 k):ℂ)-
      3*∫ t in Icc (0:ℝ) T,gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s*t) := by
  have w : (waveSign s:ℂ)*waveSign s=1 := by cases s <;> simp [waveSign]
  rw [cutSym_eq hν,polar_ft,polar_tt,w]
  ring

/-- **The diagonal of the periodic cut is `d^T` up to the sampling rate.** -/
theorem diag_rate {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) (s : Bool) :
    ‖cutSym ν T k s s-dsym ν T (k,s)‖ ≤ (3/ν+3*T)*cubeErr ν T N := by
  obtain ⟨W,hWd⟩ : ∃ W,W=bareFrequency ν (gridPoint 0 k) := ⟨_,rfl⟩
  have hW : ν ≤ W := hWd ▸ omega_ge hν _
  have hW0 : 0<W := hν.trans_le hW
  have ew : om ν (gwv k)=W := hWd ▸ rfl
  have eh : ∀ t,h205 ν t (gwv k)=h205 ν t (gridPoint 0 k).2 := fun t => rfl
  have ex : ∀ t : ℝ,‖Complex.exp (lineRate W s*t)‖=1 := by
    intro t
    have : lineRate W s*t=Complex.I*((-(waveSign s*W*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
    rw [this,Complex.norm_exp_I_mul_ofReal]
  have ce : Continuous fun t : ℝ => Complex.exp (lineRate W s*t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hc0 : ∀ q : SlabWave,Continuous fun t => h205 ν t q := fun q => by
    have h := (h_cont205 hν).comp (continuous_id.prodMk (continuous_const (y:=q)))
    exact h
  have hc : Continuous fun t => h205 ν t (gwv k) := hc0 (gwv k)
  have ed : dsym ν T (k,s)=-3*Complex.I*(waveSign s:ℂ)*h205 ν 0 (gwv k)/(W:ℂ)-
      3*∫ t in (0)..T,h205 ν t (gwv k)*Complex.exp (lineRate W s*t) := by
    subst hWd; rfl
  rw [cutSym_diag hν,← hWd,ed]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
  have i1 : IntervalIntegrable (fun t => gridCube205 ν t k*Complex.exp (lineRate W s*t)) volume 0 T :=
    ((cube_cont hν k).mul ce).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => h205 ν t (gwv k)*Complex.exp (lineRate W s*t)) volume 0 T :=
    (hc.mul ce).intervalIntegrable _ _
  have e2 : (∫ t in (0)..T,(gridCube205 ν t k-h205 ν t (gwv k))*Complex.exp (lineRate W s*t))=
      (∫ t in (0)..T,gridCube205 ν t k*Complex.exp (lineRate W s*t))-
      ∫ t in (0)..T,h205 ν t (gwv k)*Complex.exp (lineRate W s*t) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have e : -3*Complex.I*(waveSign s:ℂ)*gridCube205 ν 0 k/(W:ℂ)-
      3*(∫ t in (0)..T,gridCube205 ν t k*Complex.exp (lineRate W s*t))-
      (-3*Complex.I*(waveSign s:ℂ)*h205 ν 0 (gwv k)/(W:ℂ)-
      3*∫ t in (0)..T,h205 ν t (gwv k)*Complex.exp (lineRate W s*t))=
      (-3*Complex.I*(waveSign s:ℂ)/(W:ℂ))*(gridCube205 ν 0 k-h205 ν 0 (gwv k))-
      3*∫ t in (0)..T,(gridCube205 ν t k-h205 ν t (gwv k))*Complex.exp (lineRate W s*t) := by
    rw [e2]; ring
  rw [e]
  have nA : ‖-3*Complex.I*(waveSign s:ℂ)/(W:ℂ)‖ ≤ 3/ν := by
    have : ‖-3*Complex.I*(waveSign s:ℂ)/(W:ℂ)‖=3/W := by
      cases s <;> simp [waveSign,norm_div,Complex.norm_real,abs_of_pos hW0]
    rw [this]; gcongr
  have c0 : ‖gridCube205 ν 0 k-h205 ν 0 (gwv k)‖ ≤ cubeErr ν T N := by
    rw [eh]
    exact (cube_rate hν 0 hn hM k).trans (cubeErr_mono hν (by simpa using hT) N)
  have pt : ∀ t ∈ Set.uIoc 0 T,‖(gridCube205 ν t k-h205 ν t (gwv k))*Complex.exp (lineRate W s*t)‖ ≤
      cubeErr ν T N := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    rw [norm_mul,ex,mul_one,eh]
    exact (cube_rate hν t hn hM k).trans (cubeErr_mono hν (by rw [abs_of_pos ht.1]; exact ht.2) N)
  have ib := intervalIntegral.norm_integral_le_of_norm_le_const pt
  rw [sub_zero,abs_of_nonneg hT] at ib
  have hE : 0 ≤ cubeErr ν T N := by unfold cubeErr; positivity
  calc _ ≤ ‖-3*Complex.I*(waveSign s:ℂ)/(W:ℂ)‖*‖gridCube205 ν 0 k-h205 ν 0 (gwv k)‖+
        3*‖∫ t in (0)..T,(gridCube205 ν t k-h205 ν t (gwv k))*Complex.exp (lineRate W s*t)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul,norm_mul]; norm_num
    _ ≤ 3/ν*cubeErr ν T N+3*(cubeErr ν T N*T) := by
        gcongr
    _ = _ := by ring

/-! ### One leg: the periodic cut against `D_T`

The off-diagonal polarization part is a commutator: on the pair of `k` it equals
`(iλ_{k,s}-iλ_{k,\bar s})g_{k,s}`, `λ_{k,s}-λ_{k,\bar s}=2sΩ(k)`, hence it pairs through
`𝖩_jZ` (growing.tex le:gr-loc: "write ... `[J,H_i']` on leg `i`, with divisor `±2iΩ`"). -/

/-- Flip the polarization of leg `i`. -/
def flipS (β : SlabGrid n M × Bool) : SlabGrid n M × Bool := (β.1,!β.2)

def legFlip {j : ℕ} (i : Fin j) (α : Fin j → SlabGrid n M × Bool) : Fin j → SlabGrid n M × Bool :=
  Function.update α i (flipS (α i))

theorem legFlip_inv {j : ℕ} (i : Fin j) : Function.Involutive (legFlip (n:=n) (M:=M) i) := by
  intro α
  simp only [legFlip,Function.update_idem,Function.update_self,flipS,Bool.not_not]
  exact Function.update_eq_self i α

def legFlipE {j : ℕ} (i : Fin j) : (Fin j → SlabGrid n M × Bool) ≃ (Fin j → SlabGrid n M × Bool) :=
  (legFlip_inv i).toPerm _

theorem cs_perm {X : Type*} [Fintype X] (σ : X ≃ X) (a b g : X → ℂ) {G : ℝ} (hG : 0 ≤ G) (hg : ∀ x,‖g x‖ ≤ G) :
    ‖∑ x,conj (a x)*g x*b (σ x)‖ ≤ G*(Real.sqrt (∑ x,‖a x‖^2)*Real.sqrt (∑ x,‖b x‖^2)) := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∑ x,‖b (σ x)‖^2=∑ x,‖b x‖^2 := σ.sum_comp (fun x => ‖b x‖^2)
  calc ∑ x,‖conj (a x)*g x*b (σ x)‖ ≤ ∑ x,G*(‖a x‖*‖b (σ x)‖) := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul,norm_mul,Complex.norm_conj]
        have := hg x
        have h1 : 0 ≤ ‖a x‖ := norm_nonneg _
        have h2 : 0 ≤ ‖b (σ x)‖ := norm_nonneg _
        nlinarith [mul_nonneg h1 h2]
    _ = G*∑ x,‖a x‖*‖b (σ x)‖ := by rw [mul_sum]
    _ ≤ G*(Real.sqrt (∑ x,‖a x‖^2)*Real.sqrt (∑ x,‖b (σ x)‖^2)) := by
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [e]

theorem sqrt_coef {j : ℕ} (Z : Ten J j) : Real.sqrt (∑ α,‖tcoef pe Z α‖^2)=‖Z‖ := by
  rw [← tparseval pe_orth pe_compl Z,Real.sqrt_sq (norm_nonneg _)]

theorem tLam_flip {ν : ℝ} {j : ℕ} (i : Fin j) (α : Fin j → SlabGrid n M × Bool) :
    tLam ν (legFlip i α)=tLam ν α-lam ν (α i)+lam ν (flipS (α i)) := by
  unfold tLam legFlip
  have e : ∀ l,lam ν (Function.update α i (flipS (α i)) l)=
      Function.update (fun l => lam ν (α l)) i (lam ν (flipS (α i))) l := by
    intro l; by_cases h : l=i
    · subst h; simp
    · simp [h]
  simp only [e]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : (Finset.univ \ {i} : Finset (Fin j))=Finset.univ.erase i := by
    ext x; simp
  rw [this]; ring

theorem lam_flip {ν : ℝ} (β : SlabGrid n M × Bool) :
    lam ν β-lam ν (flipS β)=2*waveSign β.2*bareFrequency ν (gridPoint 0 β.1) := by
  rcases β with ⟨k,s⟩
  cases s <;> simp [lam,flipS,waveSign] <;> ring

/-- The coefficient of the periodic cut on leg `i`. -/
theorem cut_coef {ν : ℝ} (hν : 0<ν) (T : ℝ) {j : ℕ} (i : Fin j) (Z : Ten J j) (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (legOp (periodicCut205 ν T) i Z) α=cutSym ν T (α i).1 (α i).2 (α i).2*tcoef pe Z α+
      cutSym ν T (α i).1 (α i).2 (!(α i).2)*tcoef pe Z (legFlip i α) := by
  rw [tcoef_act (cut_act hν T) i Z α,Fintype.sum_prod_type,
    Finset.sum_eq_single (α i).1 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true,Fintype.sum_bool,legFlip,flipS]
  rcases h : α i with ⟨k,s⟩
  have hα : Function.update α i (k,s)=α := by rw [← h]; exact Function.update_eq_self i α
  cases s
  · simp only [hα,Bool.not_false]; ring
  · simp only [hα,Bool.not_true]

theorem cube_norm_le {ν : ℝ} (hν : 0<ν) {t T : ℝ} (ht : |t| ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) : ‖gridCube205 ν t k‖ ≤ (1/ν^2)^3+cubeErr ν T N := by
  have a := cube_rate hν t hn hM k
  have b := h_bound hν t (gridPoint 0 k).2
  have c := cubeErr_mono hν ht N
  have := norm_le_norm_add_norm_sub' (gridCube205 ν t k) (h205 ν t (gridPoint 0 k).2)
  unfold cubeErr at c ⊢
  linarith

theorem cutSym_norm {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) (s s' : Bool) :
    ‖cutSym ν T k s s'‖ ≤ (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N) := by
  set Bc := (1/ν^2)^3+cubeErr ν T N
  have hW : ν ≤ bareFrequency ν (gridPoint 0 k) := omega_ge hν _
  have hW0 : 0<bareFrequency ν (gridPoint 0 k) := hν.trans_le hW
  rw [cutSym_eq hν,polar_ft,polar_tt]
  have c0 : ‖gridCube205 ν 0 k‖ ≤ Bc := cube_norm_le hν (by simpa using hT) hn hM k
  have hB : 0 ≤ Bc := (norm_nonneg _).trans c0
  have pt : ∀ t ∈ Icc (0:ℝ) T,‖gridCube205 ν t k*Complex.exp (lineRate (bareFrequency ν (gridPoint 0 k)) s'*t)‖ ≤ Bc := by
    intro t ht
    have : lineRate (bareFrequency ν (gridPoint 0 k)) s'*t=
        Complex.I*((-(waveSign s'*bareFrequency ν (gridPoint 0 k)*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
    rw [norm_mul,this,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact cube_norm_le hν (by rw [abs_of_nonneg ht.1]; exact ht.2) hn hM k
  have ib := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) T) measure_Icc_lt_top pt
  rw [Real.volume_real_Icc_of_le hT,sub_zero] at ib
  have n1 : ‖(6:ℂ)*(-Complex.I*(waveSign s':ℂ)/2)‖=3 := by cases s' <;> simp [waveSign] <;> norm_num
  have n2 : ‖(6:ℂ)*((waveSign s:ℂ)*waveSign s'/2)‖=3 := by cases s <;> cases s' <;> simp [waveSign] <;> norm_num
  have n3 : ‖((bareFrequency ν (gridPoint 0 k):ℂ))⁻¹*gridCube205 ν 0 k‖ ≤ Bc/ν := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hW0.le]
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hν hW) c0 (norm_nonneg _) (inv_nonneg.2 hν.le)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (6*(-Complex.I*(waveSign s':ℂ)/2)),norm_mul (6*((waveSign s:ℂ)*waveSign s'/2)),n1,n2]
  have : 3*(Bc/ν)+3*(Bc*T)=(3/ν+3*T)*Bc := by field_simp
  nlinarith

/-- The off-diagonal multiplier `g=c_{s\bar s}/(i(λ_s-λ_{\bar s}))`. -/
def offG (ν T : ℝ) (β : SlabGrid n M × Bool) : ℂ :=
  cutSym ν T β.1 β.2 (!β.2)/(Complex.I*(lam ν β-lam ν (flipS β):ℝ))

theorem offG_spec {ν : ℝ} (hν : 0<ν) (T : ℝ) (β : SlabGrid n M × Bool) :
    cutSym ν T β.1 β.2 (!β.2)=Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ)*offG ν T β := by
  have hW0 : 0<bareFrequency ν (gridPoint 0 β.1) := hν.trans_le (omega_ge hν _)
  have hne : Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ) ≠ 0 := by
    rw [lam_flip]
    refine mul_ne_zero Complex.I_ne_zero ?_
    rw [Complex.ofReal_ne_zero]
    have : waveSign β.2 ≠ 0 := by cases β.2 <;> simp [waveSign]
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hW0.ne'
  rw [offG,mul_div_cancel₀ _ hne]

theorem offG_norm {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (β : SlabGrid n M × Bool) :
    ‖offG ν T β‖ ≤ (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν) := by
  have hW : ν ≤ bareFrequency ν (gridPoint 0 β.1) := omega_ge hν _
  have hW0 : 0<bareFrequency ν (gridPoint 0 β.1) := hν.trans_le hW
  have hd : ‖Complex.I*((lam ν β-lam ν (flipS β):ℝ):ℂ)‖=2*bareFrequency ν (gridPoint 0 β.1) := by
    rw [lam_flip,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rcases β with ⟨k,s⟩
    cases s <;> simp [waveSign,abs_of_pos hW0]
  rw [offG,norm_div,hd]
  have c := cutSym_norm hν hT hn hM β.1 β.2 (!β.2)
  have hC : 0 ≤ (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N) := (norm_nonneg _).trans c
  calc _ ≤ (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*bareFrequency ν (gridPoint 0 β.1)) := by gcongr
    _ ≤ _ := by gcongr

/-- **One leg: the periodic cut against `D_T`.** The polarization diagonal costs the sampling
rate; the off-diagonal commutator pairs through `𝖩_jZ`. -/
theorem cut_DT_leg {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    |inner ℝ Z (legOp (periodicCut205 ν T) i Z)-inner ℝ Z (legOp (DT (n:=n) (M:=M) ν T) i Z)| ≤
      (3/ν+3*T)*cubeErr ν T N*‖Z‖^2+
        2*((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*(‖cSum (perGen ν n M) Z‖*‖Z‖) := by
  set E := (3/ν+3*T)*cubeErr ν T N
  set G := (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)
  set c := tcoef pe Z
  set u := tcoef pe (cSum (perGen ν n M) Z)
  have hu : ∀ α,u α=(Complex.I*tLam ν α)*c α := tcoef_J hν Z
  have hσ : ∀ α,legFlipE (n:=n) (M:=M) i α=legFlip i α := fun _ => rfl
  rw [tinner,tinner,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : ∀ α,conj (c α)*tcoef pe (legOp (periodicCut205 ν T) i Z) α-
      conj (c α)*tcoef pe (legOp (DT (n:=n) (M:=M) ν T) i Z) α=
      conj (c α)*(cutSym ν T (α i).1 (α i).2 (α i).2-dsym ν T (α i))*c α+
      (-(conj (u α)*offG ν T (α i)*c (legFlipE i α))-conj (c α)*offG ν T (α i)*u (legFlipE i α)) := by
    intro α
    rw [cut_coef hν,tcoef_left (DT_left hν T),offG_spec hν T (α i),hσ,hu,hu,tLam_flip]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  rw [← sum_sub_distrib,Finset.sum_congr rfl (fun α _ => e α)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  have d1 : ‖∑ α,conj (c α)*(cutSym ν T (α i).1 (α i).2 (α i).2-dsym ν T (α i))*c α‖ ≤ E*‖Z‖^2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [tparseval pe_orth pe_compl Z,mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have := diag_rate hν hT hn hM (α i).1 (α i).2
    have h0 : 0 ≤ ‖c α‖ := norm_nonneg _
    calc ‖c α‖*‖cutSym ν T (α i).1 (α i).2 (α i).2-dsym ν T (α i)‖*‖c α‖
        =‖cutSym ν T (α i).1 (α i).2 (α i).2-dsym ν T ((α i).1,(α i).2)‖*‖c α‖^2 := by ring
      _ ≤ E*‖c α‖^2 := by gcongr
  have hG : 0 ≤ G := (norm_nonneg _).trans (offG_norm hν hT hn hM ((0:SlabGrid n M),true))
  have o1 := cs_perm (legFlipE i) u c (fun α => offG ν T (α i)) hG (fun α => offG_norm hν hT hn hM (α i))
  have o2 := cs_perm (legFlipE i) c u (fun α => offG ν T (α i)) hG (fun α => offG_norm hν hT hn hM (α i))
  rw [sqrt_coef,sqrt_coef] at o1 o2
  calc _ ≤ ‖∑ α,conj (c α)*(cutSym ν T (α i).1 (α i).2 (α i).2-dsym ν T (α i))*c α‖+
        (‖∑ α,conj (u α)*offG ν T (α i)*c (legFlipE i α)‖+
          ‖∑ α,conj (c α)*offG ν T (α i)*u (legFlipE i α)‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ E*‖Z‖^2+(G*(‖cSum (perGen ν n M) Z‖*‖Z‖)+G*(‖Z‖*‖cSum (perGen ν n M) Z‖)) := by
        gcongr
    _ = _ := by ring

/-- **All legs.** -/
theorem cut_DT {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    {j : ℕ} (Z : Ten J j) :
    |inner ℝ Z (cSum (periodicCut205 ν T) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)| ≤
      j*((3/ν+3*T)*cubeErr ν T N*‖Z‖^2+
        2*((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*(‖cSum (perGen ν n M) Z‖*‖Z‖)) := by
  have e : inner ℝ Z (cSum (periodicCut205 ν T) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)=
      ∑ i,(inner ℝ Z (legOp (periodicCut205 ν T) i Z)-inner ℝ Z (legOp (DT (n:=n) (M:=M) ν T) i Z)) := by
    simp only [cSum,ContinuousLinearMap.sum_apply,inner_sum,← sum_sub_distrib]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => cut_DT_leg hν hT hn hM i Z).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end

end SlabHeat3D
