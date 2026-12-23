import SlabHeat3D.M4RetPer
import SlabHeat3D.M4RetInt

/-!
# M4, le:gr-loc, third line

growing.tex le:gr-loc: `|b_0\Re⟨Z,(T_{ret})_{[j]}Z⟩-b_0⟨Z,Λ_{[j]}Z⟩|≤CjT^{-1/6}‖Z‖^2+negligible`.

On the torus `T_{ret}^{per}=6∫_0^TK_{per}(t)P(t)^*dt` is the difference of the cuts at `0` and
at `T` (`per_cut_diff`); both are compared with `D_0`, `D_T` by `cut_DT`. The equal-time
term is purely imaginary on the polarization diagonal, i.e. `⟨Z,(D_0)_{[j]}Z⟩=0` (`DT0_inner`),
and `Re D_T=-Λ` up to `T^{-1/6}` (`DT_Lam`). The open slab enters through `ret_int`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem per_cut_diff (ν T : ℝ) :
    periodicCut205 (n:=n) (M:=M) ν 0-periodicCut205 ν T=(6:ℝ) • ∫ t in Icc (0:ℝ) T,periodicReturn205 ν t := by
  unfold periodicCut205
  simp [Set.Icc_self]

theorem inner_cSum {j : ℕ} (X : Matrix J J ℝ) (Z : Ten J j) :
    inner ℝ Z (cSum X Z)=∑ i,inner ℝ Z (legOp X i Z) := by
  simp only [cSum,ContinuousLinearMap.sum_apply,inner_sum]

/-- **The equal-time term is purely imaginary on the polarization diagonal**: `⟨Z,(D_0)_{[j]}Z⟩=0`. -/
theorem DT0_inner {ν : ℝ} (hν : 0<ν) {j : ℕ} (Z : Ten J j) : inner ℝ Z (cSum (DT (n:=n) (M:=M) ν 0) Z)=0 := by
  rw [DT_eq,inner_mult (dsym_flip hν 0)]
  refine sum_eq_zero fun α _ => ?_
  have h : ∀ β : SlabGrid n M × Bool,(dsym (n:=n) (M:=M) ν 0 β).re=0 := by
    intro β
    have hi : (h205 ν 0 (gwv β.1)).im=0 := by
      have := congrArg Complex.im (h_real205 hν 0 (gwv β.1))
      simp only [Complex.conj_im] at this; linarith
    simp only [dsym,dT,intervalIntegral.integral_same,mul_zero,sub_zero]
    rw [div_eq_mul_inv,← Complex.ofReal_inv]
    simp [Complex.mul_re,Complex.mul_im,hi]
  simp [h]

/-- The cut-error of `cut_DT` at the cut `T`. -/
def cutErrT (ν T : ℝ) (N j : ℕ) (Z JZ : ℝ) : ℝ :=
  j*((3/ν+3*T)*cubeErr ν T N*Z^2+2*((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*(JZ*Z))

/-- **le:gr-loc, third line** (before `b_0` and the choice of the parameters):
`|⟨Z,(T_{ret})_{[j]}Z⟩-⟨Z,Λ_{[j]}Z⟩|` is at most the open/torus cost of `ret_int` (on every leg,
with the layer bound `m`), the sampling and commutator costs of `cut_DT` at the cuts `0` and `T`,
and `jD(1+T)^{-1/6}‖Z‖^2`. -/
theorem gr_loc_third {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q D : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ D ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {T : ℝ},0 ≤ T → ∀ {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},
      (∀ i l,‖legOp (layerP (M:=M) l) i Z‖ ≤ m) →
      |inner ℝ Z (cSum ((6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z)-
          inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)| ≤
        ‖Z‖*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
          2*(1/ν)^6*((2*R+2)*m)))))+
        (cutErrT ν 0 N j ‖Z‖ ‖cSum (perGen ν n M) Z‖+cutErrT ν T N j ‖Z‖ ‖cSum (perGen ν n M) Z‖)+
        j*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 := by
  obtain ⟨K,c,Q,hK,hc,hQ,hret⟩ := ret_int hν
  obtain ⟨D,hD,hDL⟩ := DT_Lam hν
  refine ⟨K,c,Q,D,hK,hc,hQ,hD,?_⟩
  intro n M _ ε hε hs T hT N hn hM R j Z m hm
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set Xo : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := (6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 U t
  set Xp : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := (6:ℝ) • ∫ t in Icc (0:ℝ) T,periodicReturn205 (n:=n) (M:=M) ν t
  have i1 : IntegrableOn (fun t => returnMatrix203 U t) (Icc (0:ℝ) T) := (return_cont203 U).integrableOn_Icc
  have i2 : IntegrableOn (fun t => periodicReturn205 (n:=n) (M:=M) ν t) (Icc (0:ℝ) T) :=
    (periodic_cont205 hν).integrableOn_Icc
  have hX : Xo-Xp=(6:ℝ) • ∫ t in Icc (0:ℝ) T,(returnMatrix203 U t-periodicReturn205 (n:=n) (M:=M) ν t) := by
    rw [integral_sub i1 i2,smul_sub]
  -- the open/torus leg costs
  have hA : ∀ i,|inner ℝ Z (legOp Xo i Z)-inner ℝ Z (legOp Xp i Z)| ≤
      ‖Z‖*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
          2*(1/ν)^6*((2*R+2)*m)))) := by
    intro i
    rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,← legOp_sub',hX,legOp_smul]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    refine mul_le_mul_of_nonneg_left ((hret n M hε hs hT R i Z).trans ?_) (by norm_num)
    have hs' : ∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i Z‖ ≤ (2*R+2)*m := by
      calc _ ≤ ∑ _l ∈ nearSet (n:=n) R,m := sum_le_sum fun l _ => hm i l
        _ = (nearSet (n:=n) R).card*m := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (2*R+2)*m := mul_le_mul_of_nonneg_right (by exact_mod_cast nearSet_card R)
            ((norm_nonneg _).trans (hm i 0))
    gcongr
  have hAsum : |inner ℝ Z (cSum Xo Z)-inner ℝ Z (cSum Xp Z)| ≤
      ‖Z‖*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
          2*(1/ν)^6*((2*R+2)*m))))) := by
    rw [inner_cSum,inner_cSum,← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hA i).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring_nf; rfl
  -- the torus return is the difference of the cuts
  have hXp : inner ℝ Z (cSum Xp Z)=inner ℝ Z (cSum (periodicCut205 ν 0) Z)-inner ℝ Z (cSum (periodicCut205 ν T) Z) := by
    rw [inner_cSum,inner_cSum,inner_cSum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,← legOp_sub',per_cut_diff]
  have b0 := cut_DT hν le_rfl hn hM Z
  have bT := cut_DT hν hT hn hM Z
  have d0 := DT0_inner (n:=n) (M:=M) hν Z
  have dl := hDL n M hT Z
  simp only [mul_zero,add_zero] at b0
  unfold cutErrT
  simp only [mul_zero,add_zero]
  have e : inner ℝ Z (cSum Xo Z)-inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)=
      (inner ℝ Z (cSum Xo Z)-inner ℝ Z (cSum Xp Z))+
      (inner ℝ Z (cSum (periodicCut205 ν 0) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν 0) Z))-
      (inner ℝ Z (cSum (periodicCut205 ν T) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z))-
      (inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)) := by
    rw [hXp]; linarith
  rw [e]
  calc _ ≤ |inner ℝ Z (cSum Xo Z)-inner ℝ Z (cSum Xp Z)|+
        |inner ℝ Z (cSum (periodicCut205 ν 0) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν 0) Z)|+
        |inner ℝ Z (cSum (periodicCut205 ν T) Z)-inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)|+
        |inner ℝ Z (cSum (DT (n:=n) (M:=M) ν T) Z)+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-! ### The tail beyond the cut (le:decay) -/

theorem pow_tail {L : ℝ} (p : 0 ≤ L) :
    IntegrableOn (fun t : ℝ => (1+t)^(-((7:ℝ)/6))) (Ioi L) ∧
    (∫ t in Ioi L,(1+t)^(-((7:ℝ)/6)))=6*(1+L)^(-(1:ℝ)/6) := by
  have r : -((7:ℝ)/6) < -1 := by norm_num
  have q : 0<1+L := by linarith
  have e : (fun t : ℝ => 1+t) ⁻¹' Ioi (1+L)=Ioi L := by ext; simp
  have m := measurePreserving_add_left volume (1:ℝ)
  have a := (Homeomorph.addLeft (1:ℝ)).measurableEmbedding
  have i := (m.integrableOn_comp_preimage a).mpr (integrableOn_Ioi_rpow_of_lt r q)
  have u := m.setIntegral_preimage_emb a (fun t => t^(-((7:ℝ)/6))) (Ioi (1+L))
  rw [e] at i u
  refine ⟨i,u.trans ?_⟩
  rw [integral_Ioi_rpow_of_lt r q,show -((7:ℝ)/6)+1= -1/6 by norm_num]
  ring_nf

/-- **The tail of the open-slab return in one-leg operator norm** (growing.tex le:gr-loc:
"the tails are at most `CT^{-1/6}` in one-leg operator norm by the integrable maximal entry"),
from the decay `‖K(t)‖≤C(1+t)^{-7/6}` of le:decay. -/
theorem tail_leg {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {T T' C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (d : ∀ t ∈ Icc (0:ℝ) T',‖kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖ ≤
      C*(1+t)^(-((7:ℝ)/6)))
    {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖legOp (∫ t in Ioc T T',returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) i Z‖ ≤
      6*C*(1+T)^(-(1:ℝ)/6)*‖Z‖ := by
  obtain ⟨i0,_⟩ := pow_tail (le_refl (0:ℝ))
  obtain ⟨_,eT⟩ := pow_tail hT
  have hi : IntegrableOn (fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))) (Ioi 0) := i0.const_mul C
  have hq : ∀ t,0<t → 0 ≤ C*(1+t)^(-((7:ℝ)/6)) := fun t ht => mul_nonneg hC (by positivity)
  have tl := open_tail205 hν hε hs hT hi hq d
  rw [integral_const_mul,eT] at tl
  refine (legOp_opn _ i Z).trans ?_
  calc _ ≤ C*(6*(1+T)^(-(1:ℝ)/6))*‖Z‖ := mul_le_mul_of_nonneg_right tl (norm_nonneg _)
    _ = _ := by ring

theorem cut_split (A : Matrix (Site n M) (Site n M) ℝ) {T T' : ℝ} (hT : 0 ≤ T) (hT' : T ≤ T') :
    (∫ t in Icc (0:ℝ) T',returnMatrix203 A t)=
      (∫ t in Icc (0:ℝ) T,returnMatrix203 A t)+∫ t in Ioc T T',returnMatrix203 A t := by
  have v := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((return_cont203 A).intervalIntegrable 0 T) ((return_cont203 A).intervalIntegrable T T')
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT',
    intervalIntegral.integral_of_le (hT.trans hT')] at v
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← v]

/-- **Cutting `T_{ret}` at `T`** costs `36jC(1+T)^{-1/6}‖Z‖^2` in the pairing. -/
theorem tail_inner {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {T T' C : ℝ} (hT : 0 ≤ T) (hT' : T ≤ T')
    (hC : 0 ≤ C)
    (d : ∀ t ∈ Icc (0:ℝ) T',‖kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖ ≤
      C*(1+t)^(-((7:ℝ)/6)))
    {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j) :
    |inner ℝ Z (cSum ((6:ℝ) • ∫ t in Icc (0:ℝ) T',returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z)-
      inner ℝ Z (cSum ((6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z)| ≤
      j*(36*C*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  rw [cut_split U hT hT',smul_add,inner_cSum,inner_cSum,← sum_sub_distrib]
  have e : ∀ i : Fin j,inner ℝ Z (legOp ((6:ℝ) • (∫ t in Icc (0:ℝ) T,returnMatrix203 U t)+
      (6:ℝ) • ∫ t in Ioc T T',returnMatrix203 U t) i Z)-
      inner ℝ Z (legOp ((6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 U t) i Z)=
      inner ℝ Z (legOp ((6:ℝ) • ∫ t in Ioc T T',returnMatrix203 U t) i Z) := by
    intro i; rw [legOp_add,ContinuousLinearMap.add_apply,inner_add_right]; ring
  simp only [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ i : Fin j,|inner ℝ Z (legOp ((6:ℝ) • ∫ t in Ioc T T',returnMatrix203 U t) i Z)| ≤
      36*C*(1+T)^(-(1:ℝ)/6)*‖Z‖^2 := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [legOp_smul,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have := tail_leg hν hε hs hT hC d i Z
    calc ‖Z‖*(6*‖legOp (∫ t in Ioc T T',returnMatrix203 U t) i Z‖) ≤ ‖Z‖*(6*(6*C*(1+T)^(-(1:ℝ)/6)*‖Z‖)) := by
          gcongr
      _ = _ := by ring
  refine (sum_le_sum fun i _ => b i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring_nf; rfl

end

end SlabHeat3D
