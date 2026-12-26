import SlabHeat3D.M4GradeRest
import SlabHeat3D.M4DescSeq
import SlabHeat3D.M4DiagSeq
import SlabHeat3D.M4EnergySeq
import SlabHeat3D.M4KerTail2
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.M4WeightsSeq
import SlabHeat3D.M4TestScales

/-!
# M4: the remaining errors of a middle grade, along the sequence

Read-back item 2, the errors of `grade_full` inside `grade_trial` (`restSum`), with the descent at the
cut `T_*` of the localisation (`descErr`). Along the test sequence they are at most `e_k‖x‖_-`, with
`e` exponentially small (`grade_rest_seq`). Per slab this is `grade_rest_slab`; its inputs:
* the test coefficient `N=e^{c(i+2)}‖x‖_-` (`grV_le_lamI`);
* the energy `‖w_iZ_i‖\le\sqrt{C_e}` (`energy_seq`, `facW_slab_le`);
* the diagonal error `β_D` (`diag_seq`) and the descent `e_S` at `U_*` (`desc_seq`), both negligible;
* the kernel `∫_0^{T_*}‖K‖\le C_k` and its tail `∫_{T_*}^{U_*}‖K‖\le C_k(1+T_*)^{-1/6}` (`kernel_tail`);
* `ε\le Cn^{-1/2}` (`negl_eps`) against the coarse `ρ\le e^{C_d(m+3)^4}`.
All terms but one are negligible times coarse factors; the kernel tail times `e^{c(m+2)}(2m+4)` is
exponentially small (`expSmall_Tst_sixth`), as `T_*=e^{k\log(2+k)}`.
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor EulerSum
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

/-- The descent error of level `i` at the cut `T`. -/
def descErr (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (P : ℕ) (r : ℝ) (i : ℕ) (T : ℝ) : ℝ :=
  ‖((n:ℝ)*ε) • descL (U)⁻¹ (2*(i+1)+1) (zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r)+
    b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
      (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖

/-- The errors of `grade_full` at level `i`, with `D_{mm}=`star194 and the descent bound `e_D`. -/
def restSum (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ) (rg : ℕ → ℝ)
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (T eD : ℝ) : ℝ :=
  (((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*
      cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
      harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
      ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
      ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val))))+
    |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(1+ε*rg (i+1))*
      ‖cSum (j:=2*i+4) (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖))+
  (|(n:ℝ)*ε| *(((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ (h (i+1)) t^2)*
      (ε^2*rg (i+2)*cLength (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val)))+
    ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*eD)+
    |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(ε*rg (i+1)*
      ‖(∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
        (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖)))

/-- One level of the energy: `‖w_iZ_i‖\le\sqrt{C_e}` for `i\le m`. -/
theorem facW_slab_le (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (G : Ten J 2) (P m : ℕ) {ξ r Ce : ℝ} (hξ : 0 ≤ ξ)
    (hE : testE one_pos hε hs b0 H sc a τ z χ G P m ξ r ≤ Ce) {i : ℕ} (hi : i ≤ m) :
    ‖facW i • slabSum one_pos hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (U)⁻¹ 1) G) P i r‖ ≤ Real.sqrt Ce := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hE
  unfold testE
  refine le_trans ?_ (single_le_sum (f:=fun i => (1+ξ)^(2*i+4)*
    ‖(facW i • slabSum one_pos hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (U)⁻¹ 1) G) P i r)‖^2)
    (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hi)))
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))

end slab

variable {nS : ℕ → ℕ}

/-- `e^{c(m+2)}(2m+4)(1+T_*)^{-1/6}` is exponentially small, `m=m_{\rm test}`. -/
theorem expSmall_Tst_sixth (hn : Tendsto nS atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    ExpSmall nS (fun k => Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*
      (1+Tst (nS k))^(-(1:ℝ)/6)) := by
  refine ⟨1,one_pos,?_⟩
  have hu : Tendsto (fun k => cutU (nS k)) atTop atTop := by
    unfold cutU
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 (cutDegree_seq hn))
  filter_upwards [(cutDegree_seq hn).eventually_ge_atTop 1,hu.eventually_ge_atTop (600*(c+2))] with k hk hu
  have hm := mTest_lin (nS k)
  have hm0 : 0 ≤ (mTest (nS k):ℝ) := Nat.cast_nonneg _
  have hT0 : 0 < Tst (nS k) := by unfold Tst; positivity
  have hT : (1+Tst (nS k))^(-(1:ℝ)/6) ≤ Real.exp (-(((cutDegree (nS k):ℝ)*cutU (nS k))/6)) := by
    calc (1+Tst (nS k))^(-(1:ℝ)/6) ≤ Tst (nS k)^(-(1:ℝ)/6) :=
          Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by norm_num)
      _ = _ := by unfold Tst; rw [← Real.exp_mul]; congr 1; ring
  have hj : ((2*mTest (nS k)+4:ℕ):ℝ) ≤ Real.exp (2*(mTest (nS k):ℝ)+4) := by
    push_cast; have := Real.add_one_le_exp (2*(mTest (nS k):ℝ)+4); linarith
  have h0 : 0 ≤ Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*(1+Tst (nS k))^(-(1:ℝ)/6) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  rw [abs_of_nonneg h0]
  unfold cutError
  have h1 : 0 ≤ (cutDegree (nS k):ℝ)*(cutU (nS k)-600*(c+2)) := mul_nonneg (by linarith) (by linarith)
  have h2 : (c+2)*(mTest (nS k):ℝ) ≤ (c+2)*(34*(1+(cutDegree (nS k):ℝ))) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have h3 : 0 ≤ (c+2)*((cutDegree (nS k):ℝ)-1) := mul_nonneg (by linarith) (by linarith)
  calc Real.exp (c*((mTest (nS k):ℝ)+2))*((2*mTest (nS k)+4:ℕ):ℝ)*(1+Tst (nS k))^(-(1:ℝ)/6) ≤
      Real.exp (c*((mTest (nS k):ℝ)+2))*Real.exp (2*(mTest (nS k):ℝ)+4)*
        Real.exp (-(((cutDegree (nS k):ℝ)*cutU (nS k))/6)) := by gcongr
    _ = Real.exp ((c+2)*((mTest (nS k):ℝ)+2)-((cutDegree (nS k):ℝ)*cutU (nS k))/6) := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1*(cutDegree (nS k):ℝ))) := Real.exp_le_exp.2 (by nlinarith)

set_option maxHeartbeats 16000000 in
/-- **The remaining errors of a middle grade along the sequence.** -/
theorem grade_rest_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i,∀ hi : i < mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : SlotSymmetric (h (i+1)))
        (_ : (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h (i+1))).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by
              have := mTest_le (nS k); have := hi; omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      ∃ eD : ℝ,descErr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C (Pstar (nS k)) r i (Tst (nS k)) ≤ eD ∧
        restSum (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r i rg Qg h (Tst (nS k)) eD ≤
        e k*‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  obtain ⟨βD,hβN,hβ0,hβev⟩ := diag_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat hCd
  obtain ⟨eS,heSN,hdev⟩ := desc_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨ξ,Ce,hξ0,-,ηS,-,hEev⟩ := energy_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  obtain ⟨Ek,Ck,hEk,-,hCk0,hker⟩ := kernel_tail (A:=1/aM) one_pos (by positivity)
  set mk : ℕ → ℝ := fun k => (mTest (nS k):ℝ) with hmkd
  set eN : ℕ → ℝ := fun k => Real.exp (c*(mk k+1)) with heNd
  set ρm : ℕ → ℝ := fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) with hρmd
  set Ee : ℝ := Real.sqrt Ce with hEed
  set c3 : ℝ := staticCost203 1 with hc3d
  have hc30 : 0 ≤ c3 := static_pos203 1
  have hEe0 : 0 ≤ Ee := Real.sqrt_nonneg _
  -- the coarse factors
  have hmk : Coarse nS mk := coarse_mTest hn
  have hj4 : Coarse nS (fun k => 2*mk k+4) := ((Coarse.const hn 2).mul hn hmk).add hn (Coarse.const hn 4)
  have hfw : Coarse nS (fun k => facW (mTest (nS k))) :=
    coarse_facW hn _ (Eventually.of_forall fun k => by have := mTest_le (nS k); omega)
  have heN : Coarse nS eN := coarse_exp_mTest hn hc
  have cρ : Coarse nS ρm := (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  set Nl : ℕ → ℝ := fun k => Real.sqrt 2*eN k*(facW (mTest (nS k))*(3/2*βD k))+
      ℓ1*(Real.sqrt 2*eN k*(3/2*((2*mk k+4)*(εS k*c3))*Ee))+
      ℓ1*εS k*(ρm k*((2*mk k+4)^2*(Real.sqrt 2*eN k)*Ee))+
      Real.sqrt 2*eN k*(facW (mTest (nS k))*eS k)+
      ℓ1*(εS k*ρm k*(6*(2*mk k+4)*Ck)*(Real.sqrt 2*eN k*Ee)) with hNld
  set Xt : ℕ → ℝ := fun k => Real.sqrt 2*eN k*(ℓ1*(6*(2*mk k+4)*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))*Ee)) with hXtd
  have hNl : Negl nS Nl := by
    have t1 := hβN.mul_coarse hn (((Coarse.const hn (Real.sqrt 2)).mul hn heN).mul hn
      (hfw.mul hn (Coarse.const hn (3/2))))
    have t2 := hεN.mul_coarse hn (((Coarse.const hn (ℓ1*Real.sqrt 2)).mul hn heN).mul hn
      (hj4.mul hn (Coarse.const hn (3/2*c3*Ee))))
    have t3 := hεN.mul_coarse hn ((Coarse.const hn ℓ1).mul hn (cρ.mul hn ((hj4.pow hn 2).mul hn
      (heN.mul hn (Coarse.const hn (Real.sqrt 2*Ee))))))
    have t4 := heSN.mul_coarse hn (((Coarse.const hn (Real.sqrt 2)).mul hn heN).mul hn hfw)
    have t5 := hεN.mul_coarse hn ((Coarse.const hn ℓ1).mul hn (cρ.mul hn (hj4.mul hn
      (heN.mul hn (Coarse.const hn (6*Ck*Real.sqrt 2*Ee))))))
    refine ((((t1.add hn t2).add hn t3).add hn t4).add hn t5).mono
      (Eventually.of_forall fun k => le_of_eq (congrArg _ ?_))
    simp only [Nl]; ring
  have hX : ExpSmall nS Xt := by
    refine ((expSmall_Tst_sixth hn hc).const_mul hn (Real.sqrt 2*ℓ1*6*Ck*Ee)).mono
      (Eventually.of_forall fun k => ?_)
    have hT0 : 0 ≤ (1+Tst (nS k))^(-(1:ℝ)/6) :=
      Real.rpow_nonneg (by have : 0 < Tst (nS k) := by unfold Tst; positivity
                           linarith) _
    have hm0 : 0 ≤ mk k := Nat.cast_nonneg _
    have hK0 : 0 ≤ Real.sqrt 2*ℓ1*6*Ck*Ee := by positivity
    have he : eN k ≤ Real.exp (c*((mTest (nS k):ℝ)+2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by simp only [mk]; linarith) hc)
    rw [abs_of_nonneg (by simp only [Xt]; positivity),abs_of_nonneg (by positivity)]
    simp only [Xt]
    have e2 : ((2*mTest (nS k)+4:ℕ):ℝ)=2*mk k+4 := by simp only [mk]; push_cast; ring
    rw [e2]
    calc Real.sqrt 2*eN k*(ℓ1*(6*(2*mk k+4)*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))*Ee))
        = (Real.sqrt 2*ℓ1*6*Ck*Ee)*(eN k*(2*mk k+4)*(1+Tst (nS k))^(-(1:ℝ)/6)) := by ring
      _ ≤ (Real.sqrt 2*ℓ1*6*Ck*Ee)*(Real.exp (c*((mTest (nS k):ℝ)+2))*(2*mk k+4)*(1+Tst (nS k))^(-(1:ℝ)/6)) := by
        gcongr
  refine ⟨fun k => Nl k+Xt k,(hNl.expSmall hn).add hn hX,?_⟩
  -- the eventual facts
  have e1 : ∀ᶠ k in atTop,(1:ℝ) ≤ nS k := npos_eventually hn
  have e2 : ∀ᶠ k in atTop,εS k ≤ Ek := hε.eventually (Iic_mem_nhds hEk)
  have e3 : ∀ᶠ k in atTop,εS k*ρm k ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  have e4 : ∀ᶠ k in atTop,Tst (nS k) ≤ Ustar (nS k) := by
    filter_upwards [coarse_Tst_rpow hn (C0:=1) zero_le_one (1/10000) (by norm_num)] with k hk
    rw [Real.rpow_one,abs_of_nonneg (by unfold Tst; positivity)] at hk; exact hk
  filter_upwards [hβev,hdev,hEev,e1,e2,e3,e4] with k hβk hdk hEk' hn1 hεE hερ hTU
  intro C hχ hCs hC1 i hi r hr rg Og Eg Qg hD hrg0 hrgle x h hh eh
  set G : Ten (SlabCoord (Site (nS k) (MS k))) 2 := WithLp.toLp 2 (matSlot C) with hGd
  set L := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLd
  have hL0 : 0 ≤ L := norm_nonneg _
  have hN : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val‖ ≤
      Real.exp (c*((i+2:ℕ):ℝ))*L := by
    have := grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨i+1+1,by
      have := mTest_le (nS k); omega⟩ x
    have e : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val‖=
        ‖(grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by
          have := mTest_le (nS k); omega⟩ x :
          gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val=_ from eh]; rfl
    rw [e]; convert this using 3
  have hEn := (hEk' G hCs hC1).1 r hr
  have hE0 := facW_slab_le (hε0 k) (hs k) _ _ _ _ _ _ _ G _ _ hξ0.le hEn (i:=i) hi.le
  have hE1 := facW_slab_le (hε0 k) (hs k) _ _ _ _ _ _ _ G _ _ hξ0.le hEn (i:=i+1) hi
  have hdiag := hβk C hχ hCs hC1 i hi.le r hr (rg (i+1)) (Og (i+1)) (Eg (i+1)) (Qg (i+1)) (hD (i+1) (by omega)) (hrg0 _) (hrgle _)
  have hdesc0 := hdk G hCs hC1 i hi r hr
  have hT0 : 0 ≤ Tst (nS k) := by unfold Tst; positivity
  have hUn : Ustar (nS k) ≤ nS k := Ustar_le_self hn1
  have hnA : (nS k:ℝ) ≤ 1/aM*MS k := by
    rw [one_div_mul_eq_div,le_div_iff₀ haM]; linarith [hM k]
  have hKt := hker (nS k) (MS k) hnA (εS k) (hε0 k) hεE (hs k) hT0 hTU hUn
  have hKT := hker (nS k) (MS k) hnA (εS k) (hε0 k) hεE (hs k) le_rfl hT0 (hTU.trans hUn)
  rw [add_zero,Real.one_rpow,mul_one] at hKT
  have hρ1 : rg (i+1) ≤ ρm k := hrgle _
  have hρ2 : rg (i+2) ≤ ρm k := hrgle _
  have hεr0 : 0 ≤ εS k*rg (i+1) := mul_nonneg (hε0 k) (hrg0 _)
  have hεr : εS k*rg (i+1) ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left hρ1 (hε0 k)) hερ
  obtain ⟨eD,hd,hb⟩ := grade_rest_slab (hε0 k) (hs k) (by exact_mod_cast hn1) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
    (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r i rfl rg hεr0 hεr (hrg0 _)
    Og Eg Qg (fun j hj => hD j (by omega)) h hh hN hE0 hE1 hdiag hdesc0 hT0 hTU hKt hKT
  refine ⟨eD,hd,le_trans hb ?_⟩
  have hb0 : |(nS k:ℝ)*εS k^2| ≤ ℓ1 := by rw [abs_of_nonneg (by have := hε0 k; positivity)]; exact hnε1 k
  have hfa : facW i ≤ facW (mTest (nS k)) := facW_mono hi.le
  have hi1 : (i:ℝ)+1 ≤ mk k := by simp only [mk]; exact_mod_cast hi
  have hj : ((2*i+4:ℕ):ℝ) ≤ 2*mk k+4 := by push_cast; linarith
  have hR : raiseCost 1 (2*(i+1)+1) ≤ (2*mk k+4)^2 := (raiseCost_le _).trans (by
    push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hNe : Real.exp (c*((i+2:ℕ):ℝ))*L ≤ eN k*L := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by push_cast; linarith) hc)) hL0
  set Nv := Real.exp (c*((i+2:ℕ):ℝ))*L with hNvd
  have hNv0 : 0 ≤ Nv := by positivity
  have hβ := hβ0 k
  have heS0 : 0 ≤ eS k := (norm_nonneg _).trans hdesc0
  have hTk0 : 0 ≤ (1+Tst (nS k))^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have hKt0 : 0 ≤ Ck*(1+Tst (nS k))^(-(1:ℝ)/6) := mul_nonneg hCk0 hTk0
  have hε' := hε0 k
  have hrg1 := hrg0 (i+1)
  have hrg2 := hrg0 (i+2)
  have hR0 : 0 ≤ raiseCost 1 (2*(i+1)+1) := Real.sqrt_nonneg _
  have hfw0 := (facW_pos i).le
  have hb00 : 0 ≤ |(nS k:ℝ)*εS k^2| := abs_nonneg _
  have h1 : Real.sqrt 2*Nv*(facW i*(3/2*βD k)) ≤ Real.sqrt 2*(eN k*L)*(facW (mTest (nS k))*(3/2*βD k)) := by
    gcongr
  have h2 : |(nS k:ℝ)*εS k^2| *(Real.sqrt 2*Nv*(3/2*(((2*i+4:ℕ):ℝ)*(εS k*c3))*Ee)) ≤
      ℓ1*(Real.sqrt 2*(eN k*L)*(3/2*((2*mk k+4)*(εS k*c3))*Ee)) := by
    gcongr
  have h3 : |(nS k:ℝ)*εS k| *(εS k^2*rg (i+2)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*Nv)*Ee)) ≤
      ℓ1*εS k*(ρm k*((2*mk k+4)^2*(Real.sqrt 2*(eN k*L))*Ee)) := by
    rw [abs_of_nonneg (by positivity)]
    calc (nS k:ℝ)*εS k*(εS k^2*rg (i+2)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*Nv)*Ee))
        = ((nS k:ℝ)*εS k^2)*εS k*(rg (i+2)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*Nv)*Ee)) := by ring
      _ ≤ _ := by gcongr; exact hnε1 k
  have h4 : Real.sqrt 2*Nv*(facW i*eS k+|(nS k:ℝ)*εS k^2| *(6*((2*i+4:ℕ):ℝ)*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))*Ee)) ≤
      Real.sqrt 2*(eN k*L)*(facW (mTest (nS k))*eS k+ℓ1*(6*(2*mk k+4)*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))*Ee)) := by
    gcongr
  have h5 : |(nS k:ℝ)*εS k^2| *(εS k*rg (i+1)*(6*((2*i+4:ℕ):ℝ)*Ck)*(Real.sqrt 2*Nv*Ee)) ≤
      ℓ1*(εS k*ρm k*(6*(2*mk k+4)*Ck)*(Real.sqrt 2*(eN k*L)*Ee)) := by
    gcongr
  refine le_trans (add_le_add (add_le_add h1 h2) (add_le_add (add_le_add h3 h4) h5)) (le_of_eq ?_)
  simp only [hNld,hXtd]; ring

end
end SlabHeat3D
