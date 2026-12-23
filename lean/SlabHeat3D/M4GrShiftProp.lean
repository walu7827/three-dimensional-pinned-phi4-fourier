import SlabHeat3D.M4LegFamily
import SlabHeat3D.M4PeriodicCost

/-!
# M4, le:gr-shift, second bound: open-slab against periodic propagation

growing.tex, le:gr-shift: "replace (gr-P) factor by factor by periodic
propagation. For `t≤2H` use Duhamel for the cut bonds. On input columns farther
than `C_1(H+L_n^2)` from the faces the exponential propagation bounds give an
operator difference `O(e^{-cL_n^2})` for `C_1` large; the remaining columns are
summed with Lemma gr-layer and the contractivity of both propagations."

One leg, `t≥0`, any depth `R`: with `U(t)=e^{tC^T}` (self-consistent open slab),
`P(t)=e^{tJ}` (bare periodic),
`|(U(t)-P(t))v|≤t(3ε/(2ν³)+C'e^{κt-cR})|v|+2∑_{d(l)≤R}|E_lv|`:
* `U_ε(t)-U_0(t)`: Duhamel, generators differ by `D(U_ε-U_0)`;
* far columns (`d>R`): Duhamel, `(J-C_0^T)=Γ-D(U_0-√K_per)` is face local and
  `P(s)` is exponentially local (`per_locality`), so `(J-C_0^T)P(s)E_{>R}` has
  face-local entries with the factor `e^{κs-cR}` (`far_entry`);
* near columns: both propagations are contractions.
The constants depend on `ν` only.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix Tensor FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem fric_nonneg : ∀ x : J,0 ≤ Sum.elim (0 : I → ℝ) (friction (n:=n) (M:=M)) x := by
  intro x; cases x
  · simp
  · exact (friction_le_two _).1

theorem drift_dissip {U : Matrix I I ℝ} (hu : Uᵀ=U) :
    (energyDriftMatrix U)ᵀ+(energyDriftMatrix U)ᵀᵀ=-2 • diagonal (Sum.elim (0 : I → ℝ) (friction (n:=n) (M:=M))) := by
  rw [transpose_transpose,drift_add_transpose hu,faceGamma_diag]; ext i j; simp [smul_apply]

theorem rootPert_vec {X : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ x : Field n M,(X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ c^2*(x ⬝ᵥ x)) (v : J → ℝ) :
    en (rootPert X *ᵥ v) ≤ c*en v := by
  have h1 := hX (fun i => v (Sum.inl i))
  have h2 := hX (fun i => v (Sum.inr i))
  have d : (rootPert X *ᵥ v) ⬝ᵥ (rootPert X *ᵥ v) ≤ (c*en v)^2 := by
    rw [mul_pow,en_sq]
    simp only [dotProduct,mulVec] at h1 h2 ⊢
    simp only [rootPert,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,zero_apply,zero_mul,sum_const_zero,zero_add,add_zero,neg_apply,neg_mul,sum_neg_distrib,
      mul_neg,neg_neg]
    nlinarith
  rw [← en_sq] at d
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp d

/-- **The `ε`-shift of the propagation**, `|U_ε(t)v-U_0(t)v|≤t·3ε/(2ν³)|v|`. -/
theorem eps_flow {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ} (ht : 0 ≤ t) (v : J → ℝ) :
    en (mflow (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ t v-
      mflow (energyDriftMatrix (freeRoot n M hν))ᵀ t v) ≤ rootShiftC ν ε*en v*t := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set U₀ := freeRoot n M hν
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hu₀ : U₀ᵀ=U₀ := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  refine duhamel_mflow _ _ _ (drift_dissip hu) fric_nonneg ht v fun s hs' => ?_
  have e : (energyDriftMatrix U₀)ᵀ-(energyDriftMatrix U)ᵀ=rootPert (U₀-U) := by
    rw [driftT_split hu hu₀,driftT_split hu₀ hu₀,sub_self]
    ext a b; rcases a with a|a <;> rcases b with b|b <;> simp [rootPert,sub_apply] <;> abel
  rw [e]
  have hX : ∀ x : Field n M,((U₀-U) *ᵥ x) ⬝ᵥ ((U₀-U) *ᵥ x) ≤ (rootShiftC ν ε)^2*(x ⬝ᵥ x) := by
    intro x
    have := root_shift_op (n:=n) (M:=M) hν hε hs x
    rw [show U₀-U=-(U-U₀) by abel,neg_mulVec,neg_dotProduct,dotProduct_neg,neg_neg]
    exact this
  refine (rootPert_vec hc hX _).trans ?_
  exact mul_le_mul_of_nonneg_left (en_mflow_le _ _ (drift_dissip hu₀) fric_nonneg hs'.1 v) hc

/-! ### The torus metric against depths -/

theorem vm_depth_lip (x y : Fin (n+1)) :
    min y.val (n-y.val) ≤ min x.val (n-x.val)+(zN (y-x)).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  have hx := x.isLt; have hy := y.isLt
  change min y.val (n-y.val) ≤ min x.val (n-x.val)+min (y-x).val (n+1-(y-x).val)
  rw [Fin.sub_def]
  simp only
  by_cases h : x.val ≤ y.val
  · have : (n+1-x.val+y.val)%(n+1)=y.val-x.val := by
      rw [show n+1-x.val+y.val=(y.val-x.val)+(n+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · have : (n+1-x.val+y.val)%(n+1)=n+1-x.val+y.val := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega

theorem torusSteps_eq (x y : I) : (torusSteps x y:ℝ)=((zN (y.1-x.1)).valMinAbs.natAbs:ℕ)+trd x y := by
  unfold torusSteps tnorm trd
  simp only [Prod.fst_sub,Prod.snd_sub]
  push_cast; ring

/-! ### Entries -/

theorem gamma_entry (σ : ℝ) (hσ : 0 ≤ σ) (b w : J) :
    |faceGamma (n:=n) (M:=M) b w| ≤ 2*Real.exp (-σ*faceDist (jSite b) (jSite w)) := by
  rw [faceGamma_diag]
  by_cases h : b=w
  · subst h
    rw [diagonal_apply_eq]
    rcases b with x|x
    · simp; positivity
    · simp only [Sum.elim_inr]
      have hf := friction_le_two (n:=n) (M:=M) x
      by_cases hd : faceDepth x=0
      · have : faceDist (jSite (Sum.inr x : J)) (jSite (Sum.inr x))=0 := by
          simp [faceDist,jSite,hd,trd]
        rw [this]; simp; rw [abs_of_nonneg hf.1]; linarith [hf.2]
      · have h0 : friction x=0 := by
          unfold friction faceDepth at *
          have : x.1.val ≠ 0 ∧ x.1.val ≠ n := by omega
          have a1 : x.1 ≠ 0 := fun e => this.1 (by rw [e]; rfl)
          have a2 : x.1 ≠ Fin.last n := fun e => this.2 (by rw [e]; simp)
          simp [a1,a2]
        rw [h0]; simp; positivity
  · rw [diagonal_apply_ne _ h]; simp; positivity

theorem rootPert_entry (X : Matrix I I ℝ) (b w : J) : |rootPert X b w| ≤ |X (jSite b) (jSite w)| := by
  rcases b with x|x <;> rcases w with y|y <;>
    simp [rootPert,jSite] <;> positivity

theorem delta_entry {σ L : ℝ} (hσ : 0 ≤ σ) {X : Matrix I I ℝ}
    (hX : ∀ x y,|X x y| ≤ L*Real.exp (-σ*faceDist x y)) (b w : J) :
    |(faceGamma (n:=n) (M:=M)-rootPert X) b w| ≤ (L+2)*Real.exp (-σ*faceDist (jSite b) (jSite w)) := by
  rw [sub_apply]
  have := (abs_sub _ _).trans (add_le_add (gamma_entry σ hσ b w) ((rootPert_entry X b w).trans (hX _ _)))
  linarith

/-- The exponent bookkeeping of the far columns. -/
theorem far_exponent {σ μ τ R : ℝ} (hτ : 0 ≤ τ) (h1 : 4*τ ≤ σ) (h2 : 2*τ ≤ μ) {fb fw fc tbw twc tbc N : ℝ}
    (hfb : 0 ≤ fb) (hfw : 0 ≤ fw) (htbw : 0 ≤ tbw) (htwc : 0 ≤ twc) (htri : tbc ≤ tbw+twc)
    (hR : R < fc) (hN0 : 0 ≤ N) (hN : fc-fw ≤ N) :
    τ*R+τ*(fb+fc+tbc)+τ*(fb+fw+tbw) ≤ σ*(fb+fw+tbw)+μ*(N+twc) := by
  rcases le_total fc fw with h|h
  · nlinarith
  · nlinarith

theorem trd_tri (x y z : I) : trd x z ≤ trd x y+trd y z := by
  have e (a b c : ZMod M) : (c-a).valMinAbs.natAbs≤(b-a).valMinAbs.natAbs+(c-b).valMinAbs.natAbs := by
    rw [show c-a=(b-a)+(c-b) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have a1 := e x.2.1 y.2.1 z.2.1
  have a2 := e x.2.2 y.2.2 z.2.2
  unfold trd; omega

/-- The projection on the far columns `d>R`. -/
def farP (R : ℕ) : Matrix J J ℝ := diagonal fun z => if R<faceDepth (jSite z) then 1 else 0

/-- The near layers `d(l)≤R`. -/
def nearSet (R : ℕ) : Finset (Fin (n+1)) := univ.filter fun l => min l.val (n-l.val) ≤ R

theorem far_near_sum (R : ℕ) : farP (n:=n) (M:=M) R+∑ l ∈ nearSet R,layerP l=1 := by
  ext a b
  simp only [farP,layerP,add_apply,Matrix.sum_apply,diagonal_apply,one_apply]
  by_cases h : a=b
  · subst h
    simp only [if_true]
    by_cases hf : R<faceDepth (jSite a)
    · rw [if_pos hf]
      have : ∀ l ∈ nearSet (n:=n) R,(if (jSite a).1=l then (1:ℝ) else 0)=0 := by
        intro l hl
        simp only [nearSet,mem_filter] at hl
        rw [if_neg]; intro e; rw [← e] at hl; unfold faceDepth at hf; omega
      rw [sum_congr rfl this]; simp
    · rw [if_neg hf,zero_add,Finset.sum_ite_eq]
      rw [if_pos]; simp only [nearSet,mem_filter,mem_univ,true_and]; unfold faceDepth at hf; omega
  · simp [h]

theorem nearSet_card (R : ℕ) : (nearSet (n:=n) R).card ≤ 2*R+2 := by
  have sub : nearSet (n:=n) R ⊆ univ.filter (fun l : Fin (n+1) => l.val ≤ R) ∪
      univ.filter (fun l : Fin (n+1) => n-R ≤ l.val) := by
    intro l hl
    simp only [nearSet,mem_filter,mem_univ,true_and] at hl
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have c1 : (univ.filter (fun l : Fin (n+1) => l.val ≤ R)).card ≤ R+1 := by
    have := card_le_card_of_injOn (s:=univ.filter (fun l : Fin (n+1) => l.val ≤ R)) (fun l : Fin (n+1) => l.val) (t:=range (R+1))
      (fun l hl => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := l.isLt; simp only; omega)))
      (fun a _ b _ h => Fin.ext h)
    simpa using this
  have c2 : (univ.filter (fun l : Fin (n+1) => n-R ≤ l.val)).card ≤ R+1 := by
    have := card_le_card_of_injOn (s:=univ.filter (fun l : Fin (n+1) => n-R ≤ l.val)) (fun l : Fin (n+1) => n-l.val) (t:=range (R+1))
      (fun l hl => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := l.isLt; simp only; omega)))
      (fun a ha b hb h => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have := a.isLt; have := b.isLt; exact Fin.ext (by simp only at h; omega))
    simpa using this
  omega

/-- **The far entries**: `(Γ-D(X))P(s)E_{>R}` has face-local entries with the
factor `e^{κ|s|-τR}`. -/
theorem far_entry {ν σ L κ μ : ℝ} (hν : 0<ν) (hσ : 0<σ) (hL : 0 ≤ L) (hμ : 0<μ)
    (hper : ∀ (t : ℝ) (b c : J),|perMat ν n M t b c| ≤ Real.exp (abs t*κ)*Real.exp (-(μ*torusDist b c)))
    {X : Matrix I I ℝ} (hX : ∀ x y,|X x y| ≤ L*Real.exp (-σ*faceDist x y)) (s : ℝ) (R : ℕ) (b c : J) :
    |((faceGamma (n:=n) (M:=M)-rootPert X)*perMat ν n M s*farP R : Matrix J J ℝ) b c| ≤
      ((L+2)*(2*(4*(1+1/(min (σ/4) (μ/2)))*(2*(1+1/(min (σ/4) (μ/2))))^2))*Real.exp (abs s*κ)*
        Real.exp (-(min (σ/4) (μ/2))*R))*Real.exp (-(min (σ/4) (μ/2))*faceDist (jSite b) (jSite c)) := by
  set τ := min (σ/4) (μ/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have h1 : 4*τ ≤ σ := by have := min_le_left (σ/4) (μ/2); linarith
  have h2 : 2*τ ≤ μ := by have := min_le_right (σ/4) (μ/2); linarith
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hNt : 0 ≤ Nt := by positivity
  rw [farP,mul_diagonal]
  by_cases hf : R<faceDepth (jSite c)
  swap
  · rw [if_neg hf,mul_zero,abs_zero]; positivity
  rw [if_pos hf,mul_one,mul_apply]
  set fb := faceDepth (jSite b); set fc := faceDepth (jSite c)
  have pt : ∀ w,|(faceGamma (n:=n) (M:=M)-rootPert X) b w*perMat ν n M s w c| ≤
      (L+2)*Real.exp (abs s*κ)*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
        Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
    intro w
    rw [abs_mul]
    have d := delta_entry hσ.le hX b w
    have p := hper s w c
    have e1 : Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c)) ≤
        Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have hT : torusDist w c=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)+trd (jSite w) (jSite c) :=
        torusSteps_eq _ _
      rw [hT]
      have lip := vm_depth_lip (jSite w).1 (jSite c).1
      have tri := trd_tri (jSite b) (jSite w) (jSite c)
      unfold faceDist
      push_cast
      have := far_exponent (σ:=σ) (μ:=μ) (τ:=τ) (R:=R) hτ.le h1 h2 (fb:=fb) (fw:=faceDepth (jSite w)) (fc:=fc)
        (tbw:=trd (jSite b) (jSite w)) (twc:=trd (jSite w) (jSite c)) (tbc:=trd (jSite b) (jSite c))
        (N:=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast tri) (by exact_mod_cast hf) (Nat.cast_nonneg _)
        (by
          have l2 : faceDepth (jSite c) ≤ faceDepth (jSite w)+(zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs := lip
          have l3 : (faceDepth (jSite c):ℝ) ≤ faceDepth (jSite w)+((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ) := by
            exact_mod_cast l2
          linarith)
      linarith
    calc abs ((faceGamma (n:=n) (M:=M)-rootPert X) b w)*abs (perMat ν n M s w c)
        ≤ ((L+2)*Real.exp (-σ*faceDist (jSite b) (jSite w)))*(Real.exp (abs s*κ)*Real.exp (-(μ*torusDist w c))) :=
          mul_le_mul d p (abs_nonneg _) (by positivity)
      _ = (L+2)*Real.exp (abs s*κ)*(Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ (L+2)*Real.exp (abs s*κ) by positivity)
          linarith
  have sw : ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) ≤ 2*Nt := by
    rw [Fintype.sum_sum_type]
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
    have := face_sum (n:=n) (M:=M) hτ (Sum.elim id id b)
    linarith
  calc |∑ w,(faceGamma (n:=n) (M:=M)-rootPert X) b w*perMat ν n M s w c|
      ≤ ∑ w,(L+2)*Real.exp (abs s*κ)*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          Real.exp (-τ*faceDist (jSite b) (jSite w)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => pt w)
    _ = (L+2)*Real.exp (abs s*κ)*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) := by rw [mul_sum]
    _ ≤ (L+2)*Real.exp (abs s*κ)*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*(2*Nt) :=
        mul_le_mul_of_nonneg_left sw (by positivity)
    _ = _ := by ring

theorem per_mulVec (ν t : ℝ) (v : J → ℝ) : mflow (perGen ν n M) t v=perMat ν n M t *ᵥ v :=
  mflow_mulVec _ _ _

theorem per_contract {ν : ℝ} (hν : 0<ν) (t : ℝ) (v : J → ℝ) : en (mflow (perGen ν n M) t v) ≤ en v :=
  en_le_of_dot (mflow_skew_contract (perGen_skew hν) t v)

/-- **Far columns**: `|(U_0(t)-P(t))E_{>R}v|≤Qe^{κt-τR}t|v|`. -/
theorem far_flow {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ Q : ℝ,0 ≤ κ ∧ 0<τ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {t : ℝ},0 ≤ t → ∀ (R : ℕ) (v : SlabCoord (Site n M) → ℝ),
      en (mflow (energyDriftMatrix (freeRoot n M hν))ᵀ t (farP R *ᵥ v)-mflow (perGen ν n M) t (farP R *ᵥ v)) ≤
        Q*Real.exp (t*κ)*Real.exp (-τ*R)*en v*t := by
  obtain ⟨κ,μ,hκ,hμ,hper⟩ := per_locality hν
  obtain ⟨σ,hσ,L,hL,hX⟩ := face_root_exp hν
  set τ := min (σ/4) (μ/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  set Qf := (L+2)*(2*Nt)
  refine ⟨κ,τ,2*Qf*Nt,hκ,hτ,by positivity,?_⟩
  intro n M _ t ht R v
  have hu₀ : (freeRoot n M hν)ᵀ=freeRoot n M hν := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hp := bare_root_symm (n:=n) (M:=M) hν
  refine duhamel_mflow _ _ _ (drift_dissip hu₀) fric_nonneg ht _ fun s hs => ?_
  have eB : perGen ν n M-(energyDriftMatrix (freeRoot n M hν))ᵀ=
      faceGamma (n:=n) (M:=M)-rootPert (freeRoot n M hν-bareRoot ν n M) := by
    rw [driftT_split hu₀ hp,perGen]; abel
  rw [eB,per_mulVec,mulVec_mulVec,mulVec_mulVec]
  have hG := far_entry hν hσ hL.le hμ (hper n M) (hX n M) s R
  have sch := face_schur hτ (by positivity) _ hG v
  refine sch.trans ?_
  have es : Real.exp (abs s*κ) ≤ Real.exp (t*κ) := by
    rw [abs_of_nonneg hs.1]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hκ)
  have h0 : 0 ≤ en v := norm_nonneg _
  have : 2*(Qf*Real.exp (abs s*κ)*Real.exp (-τ*R))*Nt*en v ≤ 2*(Qf*Real.exp (t*κ)*Real.exp (-τ*R))*Nt*en v := by
    have : 0 ≤ Qf := by positivity
    gcongr
  refine this.trans (le_of_eq ?_)
  ring

theorem near_flow {ν : ℝ} (hν : 0<ν) {t : ℝ} (ht : 0 ≤ t) (u : J → ℝ) :
    en (mflow (energyDriftMatrix (freeRoot n M hν))ᵀ t u-mflow (perGen ν n M) t u) ≤ 2*en u := by
  have hu₀ : (freeRoot n M hν)ᵀ=freeRoot n M hν := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have a := en_mflow_le _ _ (drift_dissip hu₀) fric_nonneg ht u
  have b := per_contract hν t u
  have := en_sub (mflow (energyDriftMatrix (freeRoot n M hν))ᵀ t u) (mflow (perGen ν n M) t u)
  linarith

theorem oneLeg_mulVec (U : Matrix I I ℝ) (t : ℝ) (v : J → ℝ) :
    mflow (energyDriftMatrix U)ᵀ t v=oneLegMat U t *ᵥ v := mflow_mulVec _ _ _

/-- **le:gr-shift, one leg, open against periodic**:
`|(U(t)-P(t))v|≤(3ε/(2ν³)+Qe^{κt-τR})t|v|+2∑_{d(l)≤R}|E_lv|`. -/
theorem one_leg_compare {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ Q : ℝ,0 ≤ κ ∧ 0<τ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ},
      0 ≤ t → ∀ (R : ℕ) (v : SlabCoord (Site n M) → ℝ),
      en ((oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-perMat ν n M t) *ᵥ v) ≤
        (rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R))*t*en v+
          ∑ l ∈ nearSet (n:=n) R,2*en (layerP (M:=M) l *ᵥ v) := by
  obtain ⟨κ,τ,Q,hκ,hτ,hQ,hfar⟩ := far_flow hν
  refine ⟨κ,τ,Q,hκ,hτ,hQ,?_⟩
  intro n M _ ε hε hs t ht R v
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A₀ := (energyDriftMatrix (freeRoot n M hν))ᵀ
  set P := perGen ν n M
  have hv : v=farP R *ᵥ v+∑ l ∈ nearSet (n:=n) R,layerP (M:=M) l *ᵥ v := by
    conv_lhs => rw [← Matrix.one_mulVec v,← far_near_sum (n:=n) (M:=M) R]
    rw [add_mulVec,Matrix.sum_mulVec]
  have split : (oneLegMat U t-perMat ν n M t) *ᵥ v=
      (mflow (energyDriftMatrix U)ᵀ t v-mflow A₀ t v)+(mflow A₀ t (farP R *ᵥ v)-mflow P t (farP R *ᵥ v))+
        ∑ l ∈ nearSet (n:=n) R,(mflow A₀ t (layerP (M:=M) l *ᵥ v)-mflow P t (layerP (M:=M) l *ᵥ v)) := by
    rw [sub_mulVec,← oneLeg_mulVec,← per_mulVec]
    have e1 : mflow A₀ t v=mflow A₀ t (farP R *ᵥ v)+∑ l ∈ nearSet (n:=n) R,mflow A₀ t (layerP (M:=M) l *ᵥ v) := by
      conv_lhs => rw [hv]
      rw [map_add,map_sum]
    have e2 : mflow P t v=mflow P t (farP R *ᵥ v)+∑ l ∈ nearSet (n:=n) R,mflow P t (layerP (M:=M) l *ᵥ v) := by
      conv_lhs => rw [hv]
      rw [map_add,map_sum]
    rw [sum_sub_distrib]
    have e3 : mflow (energyDriftMatrix U)ᵀ t v-mflow P t v=
        (mflow (energyDriftMatrix U)ᵀ t v-mflow A₀ t v)+(mflow A₀ t v-mflow P t v) := by abel
    rw [e3,e1,e2]; abel
  rw [split]
  have b1 := eps_flow (n:=n) (M:=M) hν hε hs ht v
  have b2 := hfar n M ht R v
  have b3 : en (∑ l ∈ nearSet (n:=n) R,(mflow A₀ t (layerP (M:=M) l *ᵥ v)-mflow P t (layerP (M:=M) l *ᵥ v))) ≤
      ∑ l ∈ nearSet (n:=n) R,2*en (layerP (M:=M) l *ᵥ v) :=
    (en_sum _ _).trans (sum_le_sum fun l _ => near_flow hν ht _)
  have := en_add ((mflow (energyDriftMatrix U)ᵀ t v-mflow A₀ t v)+(mflow A₀ t (farP R *ᵥ v)-mflow P t (farP R *ᵥ v)))
    (∑ l ∈ nearSet (n:=n) R,(mflow A₀ t (layerP (M:=M) l *ᵥ v)-mflow P t (layerP (M:=M) l *ᵥ v)))
  have := en_add (mflow (energyDriftMatrix U)ᵀ t v-mflow A₀ t v) (mflow A₀ t (farP R *ᵥ v)-mflow P t (farP R *ᵥ v))
  have : (rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R))*t*en v=
      rootShiftC ν ε*en v*t+Q*Real.exp (t*κ)*Real.exp (-τ*R)*en v*t := by ring
  linarith

/-- **The same on a tensor leg**:
`‖(U(t)-P(t))_iW‖≤(3ε/(2ν³)+Qe^{κt-τR})t‖W‖+2∑_{d(l)≤R}‖E_{i,l}W‖`. -/
theorem leg_compare {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ Q : ℝ,0 ≤ κ ∧ 0<τ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ},
      0 ≤ t → ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-perMat ν n M t) i W‖ ≤
        (rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R))*t*‖W‖+
          ∑ l ∈ nearSet (n:=n) R,2*‖legOp (layerP (M:=M) l) i W‖ := by
  obtain ⟨κ,τ,Q,hκ,hτ,hQ,h⟩ := one_leg_compare hν
  refine ⟨κ,τ,Q,hκ,hτ,hQ,?_⟩
  intro n M _ ε hε hs t ht R j i W
  have hc0 : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  set c0 := (rootShiftC ν ε+Q*Real.exp (t*κ)*Real.exp (-τ*R))*t
  have hc : 0 ≤ c0 := by positivity
  let B : Option (Fin (n+1)) → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    fun k => match k with | none => 1 | some l => layerP l
  let c : Option (Fin (n+1)) → ℝ := fun k => match k with | none => c0 | some _ => 2
  have hnone : none ∉ (nearSet (n:=n) R).map ⟨some,Option.some_injective _⟩ := by simp
  have key := legOp_family (insert none ((nearSet (n:=n) R).map ⟨some,Option.some_injective _⟩))
    (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-perMat ν n M t) B c
    (fun k _ => by cases k <;> simp [c,hc]) (fun v => by
      rw [sum_insert hnone,sum_map]
      simp only [B,c,Function.Embedding.coeFn_mk,Matrix.one_mulVec]
      exact h n M hε hs ht R v) i W
  rw [sum_insert hnone,sum_map] at key
  simp only [B,c,Function.Embedding.coeFn_mk,legOp_one,ContinuousLinearMap.one_apply] at key
  exact key

end

end SlabHeat3D.EulerSum
