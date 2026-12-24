import SlabHeat3D.M4P1Unif

/-!
# M4, pr:dir-energy: (P1) for the one-leg main symbol

`mainQ` is the one-leg main operator of the energy at remaining time `t`:
`τ([sv∂_xb]-[∂_tb])+2b_0(6\sum_{\vec r}[φφφ\,\mathrm{jLim}]-[λa])`, in the quantized product form of
`symRD_quant`, `ret2_concrete` and `ret_weight_leg`. Its symbol is `≤-κτ` pointwise on `[0,1]`
(`main_symbol_pt`), the position factors are bounded and Lipschitz uniformly in `t∈[0,T_0]` and
`b_0∈[b_-,b_+]`, and the wave-number factors do not depend on `t`. So (P1) with uniform constants
(`p1_ten_U`) gives, on every leg of every tensor, `W_r(\mathrm{mainQ})\le-(κτ-ζ)W_r(1)+CW_r(E_R)`
(`main_P1`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

theorem quantSymC_smulG {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ) (c : ℝ) :
    quantSymC (n:=n) (M:=M) (fun i x => c*g i x) A=c • quantSymC g A := by
  unfold quantSymC
  rw [smul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [posJ_smul',Matrix.smul_mul,Matrix.mul_smul,← smul_add,smul_comm]

theorem quantSymC_split {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ) :
    quantSymC (n:=n) (M:=M) g A=∑ i,quantSymC (n:=n) (M:=M) (ι:=Unit) (fun _ => g i) (fun _ => A i) := by
  unfold quantSymC
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]

theorem quantSymC_const (m : ℝ) :
    quantSymC (n:=n) (M:=M) (ι:=Unit) (fun _ _ => 1) (fun _ _ _ => m*1)=m • (1 : Matrix _ _ ℝ) := by
  rw [quantSymC_smulA (fun _ _ => 1) (fun _ _ _ => 1) m,quantSymC_one]

variable {ν : ℝ} (p : 0<ν)

include p in
theorem jLim_cont {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (s : Bool) :
    Continuous (jLim ν g s) := by
  have cL : ∀ σ : Bool × Bool × Bool,Continuous (LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1))
      (rcw (g 2 σ.2.2))) := fun σ =>
    LT_cont p (Complex.continuous_ofReal.comp (w.cont 0 σ.1)) (Complex.continuous_ofReal.comp (w.cont 1 σ.2.1))
      (Complex.continuous_ofReal.comp (w.cont 2 σ.2.2)) w.nonneg w.nonneg w.nonneg (cbd (w.bound 0 σ.1))
      (cbd (w.bound 1 σ.2.1)) (cbd (w.bound 2 σ.2.2)) (w.decay σ.2.2)
  have cJ : Continuous fun k => (JS ν g k).re := by
    unfold JS
    exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ => cL σ)
  unfold jLim
  cases s
  · exact continuous_const.mul (cJ.comp continuous_neg)
  · exact continuous_const.mul cJ

variable {ι : Type}

theorem aB_cont (S : Finset ι) {TE TO : ι → SlabWave → ℝ} (cE : ∀ i,Continuous (TE i))
    (cO : ∀ i,Continuous (TO i)) (q : {i // i ∈ S} × Bool) (s : Bool) : Continuous (aB ν S TE TO q s) := by
  unfold aB
  have co : Continuous (om ν) := Om_cont ν
  rcases q with ⟨i,o⟩
  cases o
  · exact (co.pow 2).mul (cE i)
  · exact ((continuous_const.mul co).mul (cO i)).neg

/-- The position factors `1*clampF(u_i(t,·))` of a family with slice derivatives bounded on
`[0,T_0]×[-1,2]` are bounded and Lipschitz on `[0,1]`, uniformly in `t∈[0,T_0]`. -/
theorem gB_reg_gen (S : Finset ι) (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} {c1 d1 : ι → ℝ → ℝ → ℝ}
    (hd : ∀ i t x,HasDerivAt (fun x => c i (t,x)) (c1 i t x) x ∧ HasDerivAt (fun x => d i (t,x)) (d1 i t x) x)
    (hb : ∀ i,∃ C,0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T0,∀ x ∈ Set.Icc (-1:ℝ) 2,
      |c i (t,x)| ≤ C ∧ |c1 i t x| ≤ C ∧ |d i (t,x)| ≤ C ∧ |d1 i t x| ≤ C) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T0,
      (∀ q,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|gB S c d t q x-gB S c d t q y| ≤ C*|x-y|) ∧
      (∀ q,∀ x ∈ Set.Icc (0:ℝ) 1,|gB S c d t q x| ≤ C) := by
  classical
  choose C1 hC1 hB1 using hb
  set C := ∑ i ∈ S,C1 i
  have hle : ∀ i ∈ S,C1 i ≤ C := fun i hi => single_le_sum (f:=C1) (fun j _ => hC1 j) hi
  have hC0 : 0 ≤ C := sum_nonneg fun j _ => hC1 j
  refine ⟨C,hC0,fun t ht => ⟨?_,?_⟩⟩
  · rintro ⟨⟨i,hi⟩,b⟩ x hx y hy
    cases b
    · simp only [gB,Bool.false_eq_true,if_false]
      exact (clampF_lip01 (fun x => (hd i t x).1) (fun x hx => ((hB1 i t ht x hx).2.1)) x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hle i hi) (abs_nonneg _))
    · simp only [gB,if_true]
      exact (clampF_lip01 (fun x => (hd i t x).2) (fun x hx => ((hB1 i t ht x hx).2.2.2)) x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hle i hi) (abs_nonneg _))
  · rintro ⟨⟨i,hi⟩,b⟩ x hx
    have mem : x ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    cases b
    · simp only [gB,Bool.false_eq_true,if_false,one_mul,clampF_eq _ mem]
      exact ((hB1 i t ht x mem).1).trans (hle i hi)
    · simp only [gB,if_true,one_mul,clampF_eq _ mem]
      exact ((hB1 i t ht x mem).2.2.1).trans (hle i hi)

/-- **The one-leg main operator** of the energy at remaining time `t`. -/
def mainQ (ν τ b' T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (t : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  τ • (quantSymC (gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t)
        (fun q s k => waveSign s*nvel ν k*aB ν S TE TO q s k)-
      quantSymC (gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t) (aB ν S TE TO))+
  (2*b') • ((6:ℝ) • ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      quantSymC (ι:=Unit) (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
        (fun _ s k => jLim ν (fun l => gW ν S TE TO (r l)) s k)-
    quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
      (fun q s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) q s k*loss208 ν k))

theorem lip3 {a b c : ℝ → ℝ} {L G : ℝ} (hG0 : 0 ≤ G) {x y : ℝ} (ha : |a x-a y| ≤ L*|x-y|) (hb : |b x-b y| ≤ L*|x-y|)
    (hc : |c x-c y| ≤ L*|x-y|) (ax : |a x| ≤ G) (bx : |b x| ≤ G) (by' : |b y| ≤ G) (cy : |c y| ≤ G) :
    |a x*b x*c x-a y*b y*c y| ≤ 3*G^2*L*|x-y| := by
  have e : a x*b x*c x-a y*b y*c y=a x*b x*(c x-c y)+a x*(b x-b y)*c y+(a x-a y)*b y*c y := by ring
  rw [e]
  have hL : 0 ≤ L*|x-y| := (abs_nonneg _).trans ha
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have t1 : |a x| *|b x| *|c x-c y| ≤ G*G*(L*|x-y|) :=
    mul_le_mul (mul_le_mul ax bx (abs_nonneg _) hG0) hc (abs_nonneg _) (by positivity)
  have t2 : |a x| *|b x-b y| *|c y| ≤ G*(L*|x-y|)*G :=
    mul_le_mul (mul_le_mul ax hb (abs_nonneg _) hG0) cy (abs_nonneg _) (by positivity)
  have t3 : |a x-a y| *|b y| *|c y| ≤ (L*|x-y|)*G*G :=
    mul_le_mul (mul_le_mul ha by' (abs_nonneg _) hL) cy (abs_nonneg _) (by positivity)
  nlinarith

set_option maxHeartbeats 8000000 in
/-- **(P1) for the one-leg main symbol**: on every leg, `W_r(\mathrm{mainQ})\le-(κτ-ζ)W_r(1)+CW_r(E_R)`,
uniformly in `t∈(0,T_0)\setminus\{T_1\}`, `b_0∈[b_-,b_+]`, `j`, the other-leg weight and `Z`. -/
theorem main_P1 (S : Finset ι) {TE TO : ι → C(SlabWave,ℝ)}
    (hT : ∀ i,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    {τ κ bm bp : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hbm : 0 ≤ bm) (hbmp : bm ≤ bp)
    (H : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => 1+τ*b s x k) dt t ∧
      HasDerivAt (fun y => 1+τ*b t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
        -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤ -(κ*τ))
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ b' ∈ Set.Icc bm bp,∀ n ≥ N,∀ M (_ : NeZero M) (j : ℕ)
      (Sm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Sm.PosSemidef → ∀ (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      wLeg Sm r (mainQ (n:=n) (M:=M) ν τ b' T1 S c d (fun i => TE i) (fun i => TO i) t) Z ≤
        -(κ*τ-ζ)*wLeg Sm r 1 Z+C*wLeg Sm r (faceBand R) Z := by
  classical
  obtain ⟨Gw,Lw,hGw,hLw,w,-,hg⟩ := gW_ok p S TE TO (fun i _ => hT i)
  obtain ⟨Lφ,Gφ,hLφ,hGφ,hφ⟩ := phiW_ok S T0 hc
  obtain ⟨CX,hCX,hX⟩ := gB_reg_gen S T0 (c:=fun i q => cX (c i) q.1 q.2) (d:=fun i q => cX (d i) q.1 q.2)
    (c1:=fun i => cXX (c i)) (d1:=fun i => cXX (d i))
    (fun i t x => ⟨((piece_slice (hc i).1 T0).1 t x).2,((piece_slice (hc i).2 T0).1 t x).2⟩) (fun i => by
      obtain ⟨C1,h1,b1⟩ := (piece_slice (hc i).1 T0).2
      obtain ⟨C3,h3,b3⟩ := (piece_slice (hc i).2 T0).2
      exact ⟨C1+C3,by positivity,fun t ht x hx => ⟨by linarith [(b1 t ht x hx).2.1],by linarith [(b1 t ht x hx).2.2],
        by linarith [(b3 t ht x hx).2.1],by linarith [(b3 t ht x hx).2.2]⟩⟩)
  obtain ⟨CT,hCT,hTt⟩ := gB_reg_gen S T0 (c:=fun i => cT T1 (c i)) (d:=fun i => cT T1 (d i))
    (c1:=fun i => cX (cT T1 (c i))) (d1:=fun i => cX (cT T1 (d i)))
    (fun i t x => ⟨((cT_slice (hc i).1 T0).1 t x).1,((cT_slice (hc i).2 T0).1 t x).1⟩) (fun i => by
      obtain ⟨C1,h1,b1⟩ := (cT_slice (hc i).1 T0).2
      obtain ⟨C3,h3,b3⟩ := (cT_slice (hc i).2 T0).2
      exact ⟨C1+C3,by positivity,fun t ht x hx => ⟨by linarith [(b1 t ht x hx).1],by linarith [(b1 t ht x hx).2.1],
        by linarith [(b3 t ht x hx).1],by linarith [(b3 t ht x hx).2.1]⟩⟩)
  obtain ⟨Cg,hCg,hG⟩ := gB_reg S T0 hc
  set κ1 := {i // i ∈ S} × Bool
  have cE : ∀ i,Continuous ((fun i => ⇑(TE i)) i) := fun i => (TE i).continuous
  have cO : ∀ i,Continuous ((fun i => ⇑(TO i)) i) := fun i => (TO i).continuous
  set A' : ((κ1 ⊕ κ1) ⊕ ((Fin 3 → Option κ1) ⊕ ((Unit ⊕ κ1) ⊕ Unit))) → Bool → SlabWave → ℝ :=
    Sum.elim (Sum.elim (fun q s k => (-τ)*(waveSign s*nvel ν k*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) q s k)) (fun q s k => τ*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) q s k))
      (Sum.elim (fun r s k => (-6)*jLim ν (fun l => gW ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) (r l)) s k)
        (Sum.elim (fun q s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) q s k) q s k*
          loss208 ν k) (fun _ _ _ => (-(κ*τ))*1))) with hA'
  have hA : ∀ i s,Continuous (A' i s) := by
    rintro ((q|q)|(r|((u|q)|u))) s
    · exact continuous_const.mul ((continuous_const.mul (nvel_cont p)).mul (aB_cont S cE cO q s))
    · exact continuous_const.mul (aB_cont S cE cO q s)
    · exact continuous_const.mul (jLim_cont p (w r) s)
    · exact continuous_const.mul (loss_cont208 p)
    · exact (continuous_const.mul (aB_cont S cE cO q s)).mul (loss_cont208 p)
    · exact continuous_const
  set G3 := Gφ^3
  set B' := CX+CT+2*bp*G3+2*bp*max 1 Cg+1
  set L' := CX+CT+2*bp*(3*Gφ^2*Lφ)+2*bp*Cg
  have hbp : 0 ≤ bp := hbm.trans hbmp
  have hB'0 : 0 ≤ B' := by positivity
  have hL'0 : 0 ≤ L' := by positivity
  obtain ⟨R,N,C,hC0,hP⟩ := p1_ten_U A' hA hζ hB'0 hL'0
  refine ⟨R,N,C,hC0,fun t ht hT1 b' hb' n hn M _ j Sm hSm r Z => ?_⟩
  have htI : t ∈ Set.Icc 0 T0 := ⟨ht.1.le,ht.2.le⟩
  have hb'0 : 0 ≤ b' := hbm.trans hb'.1
  set g' : ((κ1 ⊕ κ1) ⊕ ((Fin 3 → Option κ1) ⊕ ((Unit ⊕ κ1) ⊕ Unit))) → ℝ → ℝ :=
    Sum.elim (Sum.elim (gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t)
      (gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t))
      (Sum.elim (fun r x => (2*b')*(phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x))
        (Sum.elim (fun q x => (2*b')*Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) q x) (fun _ _ => 1))) with hg'
  have hpos : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g' i u*A' i s k := by
    intro u hu s k
    obtain ⟨dt,dx,h1,h2,h3⟩ := H t ht hT1 u hu.1 hu.2 (-sgnW s k)
    have hm := main_symbol_pt p S (fun i => (hT i).2.2.1) (fun i => (hT i).2.2.2) hc hbe w hg hT1 hu.1 hu.2 s k
      ⟨dt,dx,h1,h2,h3 b' hb'⟩
    simp only [Fintype.sum_sum_type,hg',hA',Sum.elim_inl,Sum.elim_inr] at hm ⊢
    have e1 : ∑ x,gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t x u*
        (-τ*(waveSign s*nvel ν k*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k))=
        -τ*∑ x,gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t x u*
          (waveSign s*nvel ν k*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x,gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t x u*
        (τ*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k)=
        τ*∑ x,gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t x u*
          aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e3 : ∑ x : Fin 3 → Option κ1,2*b'*(phiW τ S c d t (x 0) u*phiW τ S c d t (x 1) u*phiW τ S c d t (x 2) u)*
        (-6*jLim ν (fun l => gW ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) (x l)) s k)=
        -(2*b')*∑ x : Fin 3 → Option κ1,phiW τ S c d t (x 0) u*phiW τ S c d t (x 1) u*phiW τ S c d t (x 2) u*
          (6*jLim ν (fun l => gW ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) (x l)) s k) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e4 : ∑ x : Unit,2*b'*1*(1*loss208 ν k)=2*b'*∑ x : Unit,1*(1*loss208 ν k) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e5 : ∑ x : κ1,2*b'*gB S c d t x u*(τ*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k*loss208 ν k)=
        2*b'*∑ x : κ1,gB S c d t x u*(τ*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k*loss208 ν k) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e6 : ∑ x : Unit,(1:ℝ)*(-(κ*τ)*1)=-(κ*τ) := by simp
    rw [e1,e2,e3,e4,e5,e6]
    linarith
  have hφb : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|phiW τ S c d t r x| ≤ Gφ := fun r => (hφ t htI τ hτ r).2
  have hφl : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,
      |phiW τ S c d t r x-phiW τ S c d t r y| ≤ Lφ*|x-y| := fun r => (hφ t htI τ hτ r).1
  have h2b : |2*b'| ≤ 2*bp := by rw [abs_of_nonneg (by positivity)]; linarith [hb'.2]
  have hm1 : (1:ℝ) ≤ max 1 Cg := le_max_left _ _
  have p1 : 0 ≤ 2*bp*G3 := by positivity
  have p2 : 0 ≤ 2*bp*max 1 Cg := by positivity
  have p3 : 0 ≤ 2*bp*(3*Gφ^2*Lφ) := by positivity
  have p4 : 0 ≤ 2*bp*Cg := by positivity
  have hbd : ∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g' i x| ≤ B' := by
    rintro ((q|q)|(r|((u|q)|u))) x hx <;> simp only [hg',Sum.elim_inl,Sum.elim_inr]
    · have := (hX t htI).2 q x hx; linarith
    · have := (hTt t htI).2 q x hx; linarith
    · have e : |2*b'*(phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)|=
          |2*b'| *(|phiW τ S c d t (r 0) x| *|phiW τ S c d t (r 1) x| *|phiW τ S c d t (r 2) x|) := by
        simp only [abs_mul]
      rw [e]
      have h3 : |phiW τ S c d t (r 0) x| *|phiW τ S c d t (r 1) x| *|phiW τ S c d t (r 2) x| ≤ G3 :=
        (mul_le_mul (mul_le_mul (hφb _ x hx) (hφb _ x hx) (abs_nonneg _) hGφ) (hφb _ x hx) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have := mul_le_mul h2b h3 (by positivity) (by positivity)
      linarith
    · rw [mul_one,abs_of_nonneg (by positivity)]
      have : 2*b' ≤ 2*bp*max 1 Cg := by nlinarith [hb'.2]
      linarith
    · have := (hG t htI).2 (Sum.inr q) x hx
      simp only [Sum.elim_inr] at this
      rw [abs_mul]
      have := mul_le_mul h2b this (abs_nonneg _) (by positivity)
      linarith
    · rw [abs_one]; linarith
  have hlip : ∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g' i x-g' i y| ≤ L'*|x-y| := by
    have hxy : ∀ x y : ℝ,0 ≤ |x-y| := fun _ _ => abs_nonneg _
    rintro ((q|q)|(r|((u|q)|u))) x hx y hy <;> simp only [hg',Sum.elim_inl,Sum.elim_inr]
    · have := (hX t htI).1 q x hx y hy
      have : (CT+2*bp*(3*Gφ^2*Lφ)+2*bp*Cg)*|x-y| ≥ 0 := by have := hxy x y; positivity
      nlinarith
    · have := (hTt t htI).1 q x hx y hy
      have : (CX+2*bp*(3*Gφ^2*Lφ)+2*bp*Cg)*|x-y| ≥ 0 := by have := hxy x y; positivity
      nlinarith
    · have l3 := lip3 hGφ (hφl (r 0) x hx y hy) (hφl (r 1) x hx y hy) (hφl (r 2) x hx y hy) (hφb _ x hx)
        (hφb _ x hx) (hφb _ y hy) (hφb _ y hy)
      rw [← mul_sub,abs_mul]
      have := mul_le_mul h2b l3 (abs_nonneg _) (by positivity)
      have : (CX+CT+2*bp*Cg)*|x-y| ≥ 0 := by have := hxy x y; positivity
      nlinarith
    · rw [sub_self,abs_zero]; have := hxy x y; positivity
    · have := (hG t htI).1 (Sum.inr q) x hx y hy
      simp only [Sum.elim_inr] at this
      rw [← mul_sub,abs_mul]
      have := mul_le_mul h2b this (abs_nonneg _) (by positivity)
      have : (CX+CT+2*bp*(3*Gφ^2*Lφ))*|x-y| ≥ 0 := by have := hxy x y; positivity
      nlinarith
    · rw [sub_self,abs_zero]; have := hxy x y; positivity
  have hP' := hP g' hbd hlip hpos n hn M ‹_› j Sm hSm r Z
  have hid : quantSymC (n:=n) (M:=M) g' A'=-(mainQ (n:=n) (M:=M) ν τ b' T1 S c d (fun i => TE i) (fun i => TO i) t)-
      (κ*τ) • (1 : Matrix _ _ ℝ) := by
    simp only [hg',hA',quantSymC_sum,quantSymC_smulA,quantSymC_smulG,quantSymC_one]
    rw [quantSymC_split (fun (r : Fin 3 → Option κ1) x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)]
    simp only [mainQ]
    module
  rw [hid,show ∀ X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,-X-Y=(-1:ℝ) • X-Y from fun X Y => by simp,
    wLeg_sub,wLeg_smul,wLeg_smul] at hP'
  nlinarith

end
end SlabHeat3D
