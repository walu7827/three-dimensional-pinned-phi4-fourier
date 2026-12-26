import SlabHeat3D.M4DampSeq
import SlabHeat3D.M4GrSumSeq
import SlabHeat3D.M4WeightCont

/-!
# M4: the artificial damping of the test along the sequence

pr:dir-energy, end: with `V_i=\int_0^{B_*}\|Z_i\|^2` and `L_i=\int_0^{B_*}A_i`, "by the uniform bound
`L_k\le CB_*j_ke^{-c_2j_k}`, and for `i>k` Lemma le:gr-sum gives `s_iV_i+(1-δ_1)L_i\le(1+δ_1)L_{i-1}+B_*η_*`,
`L_i\le Cj_iV_i`". `damp_seq`: along the sequence of the test, for every weight `c<c_2=\log(1+ξ)`
(`ξ` the weight of `energy_seq`), `\int_0^{B_*}\sum_ie^{c(i+2)}|s_i|\|Z_i\|` is below one
`ExpSmall` sequence, uniformly in the normalized source. The inputs are `grsum_seq` (`hrec`),
`Lam_bounds` (`hL`), `energy_seq` (the start `L_k`), `damp_total` and `damp_seq_small`.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

theorem dampR_mono_l0 (j : ℕ → ℝ) {C e B l0 l0' : ℝ} (h : ℕ) (hl : l0 ≤ l0') :
    dampR j C e B l0 h ≤ dampR j C e B l0' h := by
  unfold dampR
  gcongr

/-- **The damping of a family `Z_i` with the inputs of `damp_total`**: the level form of le:gr-sum
(`hrec`), the bounds of `Λ` and the start `\|Z_k\|^2\le C_e(1+ξ)^{-(2k+4)}` on `[0,B]`. -/
theorem damp_generic {ν : ℝ} (n M : ℕ) [NeZero M] {l₀ l₁ : ℝ} (hl₀ : 0<l₀)
    (hlam : ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
      j*l₀*‖Z‖^2 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ∧ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ≤ j*l₁*‖Z‖^2)
    {b0 ℓ1 δ e B ξ Ce c : ℝ} (hb0 : 0 ≤ b0) (hb1 : b0 ≤ ℓ1) (hδ1 : δ<1) (he : 0 ≤ e) (hB0 : 0 ≤ B) (hB : B ≤ 1+cutDegree n)
    (hξ : 0<ξ) (hc : 0 ≤ c)
    (Z : (i : ℕ) → ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (hZc : ∀ i,Continuous (Z i))
    (hrec : ∀ i,1 ≤ i → i ≤ mTest n → scTest n i*(∫ u in (0)..B,‖Z i u‖^2)+
      (1-δ)*(∫ u in (0)..B,b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u))) ≤
      (1+δ)*(∫ u in (0)..B,b0*inner ℝ (Z (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (Z (i-1) u)))+e)
    (hE : ∀ u ∈ Icc 0 B,(1+ξ)^(2*cutDegree n+4)*‖Z (cutDegree n) u‖^2 ≤ Ce) :
    ∫ u in (0)..B,∑ i ∈ range (mTest n+1),Real.exp (c*((i+2:ℕ):ℝ))*(|scTest n i| * ‖Z i u‖) ≤
      ∑ x ∈ range (hStar n),Real.exp (c*((cutDegree n+(x+1)+2:ℕ):ℝ))*
        dampR (penJ n) (max ℓ1 0*max l₁ 0) e B
          (4*max ℓ1 0*max l₁ 0*max Ce 0*(1+(cutDegree n:ℝ))^2*Real.exp (-(2*Real.log (1+ξ)*cutDegree n))) (x+1) := by
  set K := cutDegree n with hKd
  set H := hStar n with hHd
  set L1 := max l₁ 0 with hL1d
  set ℓ1' := max ℓ1 0 with hℓ1'
  have hL10 : 0 ≤ L1 := le_max_right _ _
  have hℓ10 : 0 ≤ ℓ1' := le_max_right _ _
  set Ce' := max Ce 0 with hCe'd
  have hCe0 : 0 ≤ Ce' := le_max_right _ _
  set ℓf : ℕ → ℝ := fun h => ∫ u in (0)..B,b0*inner ℝ (Z (K+h) u)
    (cSum (j:=2*(K+h)+4) (LamM (n:=n) (M:=M) ν) (Z (K+h) u)) with hℓfd
  have hint : ∀ i,Continuous fun u => b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) :=
    fun i => continuous_const.mul ((hZc i).inner ((cSum (LamM (n:=n) (M:=M) ν)).continuous.comp (hZc i)))
  have hin0 : ∀ i u,0 ≤ inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) := fun i u =>
    le_trans (by have := hl₀.le; positivity) (hlam (Z i u)).1
  have hpt : ∀ i u,b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) ≤
      ℓ1'*L1*((2*i+4:ℕ):ℝ)*‖Z i u‖^2 := fun i u => by
    have h1 := (hlam (Z i u)).2
    have h2 : ((2*i+4:ℕ):ℝ)*l₁*‖Z i u‖^2 ≤ ((2*i+4:ℕ):ℝ)*L1*‖Z i u‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) (sq_nonneg _)
    have h4 : 0 ≤ ((2*i+4:ℕ):ℝ)*L1*‖Z i u‖^2 := by positivity
    calc b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) ≤
          ℓ1'*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) :=
          mul_le_mul_of_nonneg_right (hb1.trans (le_max_left _ _)) (hin0 i u)
      _ ≤ ℓ1'*(((2*i+4:ℕ):ℝ)*L1*‖Z i u‖^2) := mul_le_mul_of_nonneg_left (h1.trans h2) hℓ10
      _ = _ := by ring
  have hpt0 : ∀ i u,0 ≤ b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) := fun i u =>
    mul_nonneg hb0 (hin0 i u)
  have hsc0 : ∀ i ≤ K,scTest n i=0 := fun i hi => by unfold scTest; rw [if_pos hi]
  have hsc : ∀ h,1 ≤ h → h ≤ H → scTest n (K+h)=penS (penJ n) h := fun h h1 _ => by
    unfold scTest; rw [if_neg (by omega),Nat.add_sub_cancel_left]
  have hj : ∀ h,1 ≤ h → h ≤ H → 0 < penJ n h := fun h _ _ => by unfold penJ; positivity
  have hℓf0 : ∀ h,0 ≤ ℓf h := fun h => intervalIntegral.integral_nonneg hB0 fun u _ => hpt0 _ u
  have hL : ∀ h,1 ≤ h → h ≤ H → ℓf h ≤ (ℓ1'*L1)*penJ n h*(∫ u in (0)..B,‖Z (K+h) u‖^2) := by
    intro h _ _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hB0 ((hint _).intervalIntegrable _ _)
      ((continuous_const.mul ((hZc _).norm.pow 2)).intervalIntegrable _ _) fun u _ => ?_
    refine (hpt _ u).trans (le_of_eq ?_)
    unfold penJ; push_cast; ring
  have hrec' : ∀ h,1 ≤ h → h ≤ H → penS (penJ n) h*(∫ u in (0)..B,‖Z (K+h) u‖^2)+(1-δ)*ℓf h ≤
      (1+δ)*ℓf (h-1)+e := by
    intro h h1 hh
    obtain ⟨h',rfl⟩ : ∃ h',h=h'+1 := ⟨h-1,by omega⟩
    have := hrec (K+(h'+1)) (by omega) (by show K+(h'+1) ≤ K+H; omega)
    rw [hsc (h'+1) h1 hh] at this
    simp only [Nat.add_sub_cancel,ℓf]
    exact this
  have hdt := damp_total (j:=penJ n) (C:=ℓ1'*L1) (δ:=δ) (e:=e) (B:=B) (k:=K) (H:=H) (by positivity) hδ1.le
    he hB0 (ℓ:=ℓf) (scTest n) (fun i => Real.exp (c*((i+2:ℕ):ℝ))) (fun i => (Real.exp_pos _).le)
    (fun i u => ‖Z i u‖) (fun i => (hZc i).norm) (fun _ _ => norm_nonneg _) hsc0 hsc hj hℓf0 hrec' hL
  refine hdt.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (dampR_mono_l0 _ _ ?_) (Real.exp_pos _).le)
  have hk1 : ∀ u ∈ Icc 0 B,‖Z K u‖^2 ≤ Ce'/(1+ξ)^(2*K+4) := by
    intro u hu
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (hE u hu).trans (le_max_left _ _)
  have hl0 : ℓf 0 ≤ B*(ℓ1'*L1*((2*K+4:ℕ):ℝ)*(Ce'/(1+ξ)^(2*K+4))) := by
    have e : B*(ℓ1'*L1*((2*K+4:ℕ):ℝ)*(Ce'/(1+ξ)^(2*K+4)))=∫ u in (0)..B,ℓ1'*L1*((2*K+4:ℕ):ℝ)*(Ce'/(1+ξ)^(2*K+4)) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    rw [e]
    refine intervalIntegral.integral_mono_on hB0 ((hint _).intervalIntegrable _ _) intervalIntegrable_const fun u hu => ?_
    refine (hpt (K+0) u).trans ?_
    exact mul_le_mul_of_nonneg_left (hk1 u hu) (by positivity)
  refine hl0.trans ?_
  have hKr : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hj4 : ((2*K+4:ℕ):ℝ) ≤ 4*(1+K) := by push_cast; linarith
  have hq : Ce'/(1+ξ)^(2*K+4) ≤ Ce'*Real.exp (-(2*Real.log (1+ξ)*K)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1+ξ)^(2*K) ≤ (1+ξ)^(2*K+4) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : Real.exp (-(2*Real.log (1+ξ)*K))*(1+ξ)^(2*K)=1 := by
      rw [show (1+ξ)^(2*K)=Real.exp (((2*K:ℕ):ℝ)*Real.log (1+ξ)) by
        rw [Real.exp_nat_mul,Real.exp_log (by linarith)],← Real.exp_add]
      rw [← Real.exp_zero]; congr 1; push_cast; ring
    have h3 : 0 ≤ Ce'*Real.exp (-(2*Real.log (1+ξ)*K)) := by positivity
    nlinarith
  calc B*(ℓ1'*L1*((2*K+4:ℕ):ℝ)*(Ce'/(1+ξ)^(2*K+4))) ≤ (1+K)*(ℓ1'*L1*(4*(1+K))*(Ce'*Real.exp (-(2*Real.log (1+ξ)*K)))) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **The artificial damping of the test along the sequence.** -/
theorem damp_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ c2 : ℝ,0<c2 ∧ ∀ c : ℝ,0 ≤ c → c<c2 → ∃ eD : ℕ → ℝ,ExpSmall nS eD ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∫ u in (0)..testB (nS k),∑ i ∈ range (mTest (nS k)+1),Real.exp (c*((i+2:ℕ):ℝ))*
        (|scTest (nS k) i| * ‖scSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i u‖) ≤ eD k := by
  classical
  obtain ⟨δS,eS,heK,he0,hgr⟩ := grsum_seq p nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨ξ,Ce,hξ,-,ηS,-,hen⟩ := energy_seq p nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  obtain ⟨l₀,l₁,hl₀,hlam⟩ := Lam_bounds p
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  refine ⟨Real.log (1+ξ),Real.log_pos (by linarith),fun c hc hcc => ?_⟩
  refine ⟨fun k => ∑ x ∈ range (hStar (nS k)),Real.exp (c*((cutDegree (nS k)+(x+1)+2:ℕ):ℝ))*
      dampR (penJ (nS k)) (max ℓ1 0*max l₁ 0) (eS k) (testB (nS k))
        (4*max ℓ1 0*max l₁ 0*max Ce 0*(1+(cutDegree (nS k):ℝ))^2*
          Real.exp (-(2*Real.log (1+ξ)*cutDegree (nS k)))) (x+1),?_,?_⟩
  · refine damp_seq_small hn (C:=max ℓ1 0*max l₁ 0) (D:=4*max ℓ1 0*max l₁ 0*max Ce 0) (by positivity) hc hcc (by positivity) (fun k => 4*max ℓ1 0*max l₁ 0*max Ce 0*
      (1+(cutDegree (nS k):ℝ))^2*Real.exp (-(2*Real.log (1+ξ)*cutDegree (nS k)))) eS
      (fun k => by positivity) (Eventually.of_forall fun k => le_of_eq ?_) he0 heK
    ring
  filter_upwards [hgr,hen] with k hk hE G hG hG1
  obtain ⟨-,hδ1,hrec⟩ := hk
  have hEb := (hE G hG hG1).1
  have hb00 : 0 ≤ (nS k:ℝ)*εS k^2 := by have := hε0 k; positivity
  refine damp_generic (ν:=ν) (nS k) (MS k) hl₀ (fun Z => hlam (nS k) (MS k) Z) hb00 (hnε1 k) hδ1 (he0 k)
    (by linarith [one_le_testB (nS k)]) (by linarith [testB_le (nS k)]) hξ hc _
    (fun i => continuous_const.smul (slabSum_cont p (hε0 k) (hs k) _ _ _ _ _ _ (testChi_cont _) _ _ i))
    (fun i h1 h2 => hrec G hG hG1 i h1 h2) (fun u hu => ?_)
  refine le_trans ?_ (hEb u hu)
  exact single_le_sum (f:=fun i => (1+ξ)^(2*i+4)*‖(facW i • slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
      (Pstar (nS k)) i u)‖^2) (fun i _ => by positivity)
    (mem_range.2 (Nat.lt_succ_of_le (Nat.le_add_right (cutDegree (nS k)) (hStar (nS k)))))

end
end SlabHeat3D
