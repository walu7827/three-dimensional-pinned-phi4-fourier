import SlabHeat3D.M4DampSeq2

/-!
# M4: the last level of the test is small

growing.tex, le:gr-sum, last bound: `\int_0^{B_*}N_m\,dr\le CB_*e^{-k^8}`, since
`s_m\ge e^{k^8}` (`hStar_spec`). Here it follows from the level form at `i=m`,
`s_mV_m\le(1+δ)L_{m-1}+e`, with `L_{m-1}\le Cj_{m-1}V_{m-1}` (`Lam_bounds`) and
`V_{m-1}\le B_*C_e` (`energy_seq`). `top_int_generic` for any family, `top_int_seq` along
the sequence of the test: `\int_0^{B_*}\|Z_m\|\le D(1+k)e^{-k^8/2}`, uniformly in the
normalized source. This is the input of the last rise (technical.tex, "the last uncancelled
rise costs `Ck\exp(C(k+1)^5-k^8/2)`").
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **The last level of a family with the inputs of the level form.** -/
theorem top_int_generic {ν : ℝ} (n M : ℕ) [NeZero M] {l₁ : ℝ}
    (hlam : ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
      0 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ∧ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) ≤ j*l₁*‖Z‖^2)
    {b0 ℓ1 δ e B Ce : ℝ} (hb0 : 0 ≤ b0) (hb1 : b0 ≤ ℓ1) (hδ1 : δ<1) (he : 0 ≤ e) (hB0 : 0 ≤ B)
    (Z : (i : ℕ) → ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (hZc : ∀ i,Continuous (Z i)) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : Real.exp ((cutDegree n:ℝ)^8) ≤ s)
    (hrec : s*(∫ u in (0)..B,‖Z m u‖^2)+
      (1-δ)*(∫ u in (0)..B,b0*inner ℝ (Z m u) (cSum (j:=2*m+4) (LamM (n:=n) (M:=M) ν) (Z m u))) ≤
      (1+δ)*(∫ u in (0)..B,b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u)))+e)
    (hE : ∀ u ∈ Icc 0 B,‖Z (m-1) u‖^2 ≤ Ce) :
    ∫ u in (0)..B,‖Z m u‖ ≤ Real.sqrt (B*((2*(max ℓ1 0*max l₁ 0*((2*(m-1)+4:ℕ):ℝ)*(B*max Ce 0))+e)*
      Real.exp (-((cutDegree n:ℝ)^8)))) := by
  set L1 := max l₁ 0
  set ℓ1' := max ℓ1 0
  have hL10 : 0 ≤ L1 := le_max_right _ _
  have hℓ10 : 0 ≤ ℓ1' := le_max_right _ _
  set Ce' := max Ce 0
  have hCe0 : 0 ≤ Ce' := le_max_right _ _
  set j := ((2*(m-1)+4:ℕ):ℝ)
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hint : ∀ i,Continuous fun u => b0*inner ℝ (Z i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (Z i u)) :=
    fun i => continuous_const.mul ((hZc i).inner ((cSum (LamM (n:=n) (M:=M) ν)).continuous.comp (hZc i)))
  have hV0 : 0 ≤ ∫ u in (0)..B,‖Z m u‖^2 := intervalIntegral.integral_nonneg hB0 fun u _ => sq_nonneg _
  have hLm : 0 ≤ ∫ u in (0)..B,b0*inner ℝ (Z m u) (cSum (j:=2*m+4) (LamM (n:=n) (M:=M) ν) (Z m u)) :=
    intervalIntegral.integral_nonneg hB0 fun u _ => mul_nonneg hb0 (hlam _).1
  have hL0 : 0 ≤ ∫ u in (0)..B,b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u)) :=
    intervalIntegral.integral_nonneg hB0 fun u _ => mul_nonneg hb0 (hlam _).1
  have hL : (∫ u in (0)..B,b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u))) ≤
      ℓ1'*L1*j*(B*Ce') := by
    have e1 : ℓ1'*L1*j*(B*Ce')=∫ u in (0)..B,ℓ1'*L1*j*Ce' := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]; ring
    rw [e1]
    refine intervalIntegral.integral_mono_on hB0 ((hint _).intervalIntegrable _ _) intervalIntegrable_const fun u hu => ?_
    have h1 := (hlam (Z (m-1) u)).2
    have h0 := (hlam (Z (m-1) u)).1
    have h2 : ‖Z (m-1) u‖^2 ≤ Ce' := (hE u hu).trans (le_max_left _ _)
    calc b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u))
        ≤ ℓ1'*(((2*(m-1)+4:ℕ):ℝ)*L1*‖Z (m-1) u‖^2) := by
          refine mul_le_mul (hb1.trans (le_max_left _ _)) (h1.trans ?_) h0 hℓ10
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) (sq_nonneg _)
      _ ≤ ℓ1'*(j*L1*Ce') := by gcongr
      _ = _ := by ring
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  have hV : (∫ u in (0)..B,‖Z m u‖^2) ≤ (2*(ℓ1'*L1*j*(B*Ce'))+e)*Real.exp (-((cutDegree n:ℝ)^8)) := by
    have h1 : s*(∫ u in (0)..B,‖Z m u‖^2) ≤ 2*(ℓ1'*L1*j*(B*Ce'))+e := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 1-δ) hLm
      have h2 : (1+δ)*(∫ u in (0)..B,b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u))) ≤
          2*(ℓ1'*L1*j*(B*Ce')) := by
        calc _ ≤ 2*(∫ u in (0)..B,b0*inner ℝ (Z (m-1) u) (cSum (j:=2*(m-1)+4) (LamM (n:=n) (M:=M) ν) (Z (m-1) u))) :=
              mul_le_mul_of_nonneg_right (by linarith) hL0
          _ ≤ _ := by linarith
      linarith
    have h3 : Real.exp ((cutDegree n:ℝ)^8)*(∫ u in (0)..B,‖Z m u‖^2) ≤ 2*(ℓ1'*L1*j*(B*Ce'))+e :=
      (mul_le_mul_of_nonneg_right hs hV0).trans h1
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact h3
  refine (integral_le_sqrt (hZc m).norm (fun _ => norm_nonneg _) hB0).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left hV hB0

set_option maxHeartbeats 4000000 in
/-- **The last level of the test along the sequence**: `\int_0^{B_*}\|Z_m\|\le D(1+k)^2e^{-k^8/2}`. -/
theorem top_int_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∫ u in (0)..testB (nS k),‖scSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) (mTest (nS k)) u‖ ≤
        D*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := by
  classical
  obtain ⟨δS,eS,heK,he0,hgr⟩ := grsum_seq p nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨ξ,Ce,hξ,-,ηS,-,hen⟩ := energy_seq p nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  obtain ⟨l₀,l₁,hl₀,hlam⟩ := Lam_bounds p
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  set D0 := 144*(max ℓ1 0*max l₁ 0*max Ce 0)+1 with hD0
  have hD00 : 0 ≤ D0 := by positivity
  refine ⟨Real.sqrt D0,Real.sqrt_nonneg _,?_⟩
  filter_upwards [hgr,hen,heK 0 le_rfl] with k hk hE he1 G hG hG1
  obtain ⟨-,hδ1,hrec⟩ := hk
  have hEb := (hE G hG hG1).1
  have hb00 : 0 ≤ (nS k:ℝ)*εS k^2 := by have := hε0 k; positivity
  have hm1 : 1 ≤ mTest (nS k) := mTest_pos _
  have hsc : scTest (nS k) (mTest (nS k))=penS (penJ (nS k)) (hStar (nS k)) := by
    unfold scTest mTest; rw [if_neg (by have := (hStar_spec (nS k)).1; omega),Nat.add_sub_cancel_left]
  have hss : Real.exp ((cutDegree (nS k):ℝ)^8) ≤ scTest (nS k) (mTest (nS k)) := by
    rw [hsc]; exact (hStar_spec _).2
  have hB1 := one_le_testB (nS k)
  have hBK := testB_le (nS k)
  have h := top_int_generic (ν:=ν) (nS k) (MS k) (l₁:=l₁)
    (fun Z => ⟨le_trans (by have := hl₀.le; positivity) (hlam (nS k) (MS k) Z).1,(hlam (nS k) (MS k) Z).2⟩)
    hb00 (hnε1 k) hδ1 (he0 k) (by linarith) _
    (fun i => continuous_const.smul (slabSum_cont p (hε0 k) (hs k) _ _ _ _ _ _ (testChi_cont _) _ _ i)) hm1 hss
    (hrec G hG hG1 (mTest (nS k)) hm1 le_rfl) (Ce:=Ce) (fun u hu => ?_)
  · refine h.trans ?_
    set K := (cutDegree (nS k):ℝ)
    have hK : 0 ≤ K := Nat.cast_nonneg _
    have hj : (((2*(mTest (nS k)-1)+4:ℕ)):ℝ) ≤ 72*(1+K) := by
      have := mTest_lin (nS k)
      have : ((2*(mTest (nS k)-1)+4:ℕ):ℝ) ≤ 2*(mTest (nS k):ℝ)+4 := by
        exact_mod_cast (by omega : 2*(mTest (nS k)-1)+4 ≤ 2*mTest (nS k)+4)
      linarith
    have he1' : eS k ≤ 1 := by
      have := (le_abs_self _).trans he1; simpa using this
    have hX0 : 0 ≤ max ℓ1 0*max l₁ 0*max Ce 0 := by positivity
    have hin : testB (nS k)*((2*(max ℓ1 0*max l₁ 0*(((2*(mTest (nS k)-1)+4:ℕ)):ℝ)*(testB (nS k)*max Ce 0))+eS k)*
        Real.exp (-K^8)) ≤ ((1+K)^2)^2*D0*Real.exp (-K^8) := by
      have hE0 := Real.exp_pos (-K^8)
      have h1 : max ℓ1 0*max l₁ 0*(((2*(mTest (nS k)-1)+4:ℕ)):ℝ)*(testB (nS k)*max Ce 0) ≤
          (max ℓ1 0*max l₁ 0*max Ce 0)*(72*(1+K)*(1+K)) := by
        have := mul_le_mul hj (show testB (nS k) ≤ 1+K by linarith) (by linarith) (by positivity)
        calc _ = (max ℓ1 0*max l₁ 0*max Ce 0)*((((2*(mTest (nS k)-1)+4:ℕ)):ℝ)*testB (nS k)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this hX0
      have h2 : 2*(max ℓ1 0*max l₁ 0*(((2*(mTest (nS k)-1)+4:ℕ)):ℝ)*(testB (nS k)*max Ce 0))+eS k ≤ D0*(1+K)^2 := by
        rw [hD0]; nlinarith
      have h3 : testB (nS k)*(D0*(1+K)^2) ≤ (1+K)^2*(D0*(1+K)^2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity); nlinarith
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hE0.le) (by linarith : (0:ℝ) ≤ testB (nS k))
      calc _ ≤ testB (nS k)*(D0*(1+K)^2*Real.exp (-K^8)) := by linarith
        _ = testB (nS k)*(D0*(1+K)^2)*Real.exp (-K^8) := by ring
        _ ≤ (1+K)^2*(D0*(1+K)^2)*Real.exp (-K^8) := mul_le_mul_of_nonneg_right h3 hE0.le
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt hin).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
      show Real.exp (-K^8)=Real.exp (-(K^8/2))^2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
    ring
  · refine le_trans ?_ (hEb u hu)
    have h1 := single_le_sum (f:=fun i => (1+ξ)^(2*i+4)*‖(facW i • slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
        (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
        ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
        (Pstar (nS k)) i u)‖^2) (fun i _ => by positivity)
      (mem_range.2 (by omega : mTest (nS k)-1 < mTest (nS k)+1))
    refine le_trans ?_ h1
    have : 1 ≤ (1+ξ)^(2*(mTest (nS k)-1)+4) := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_left (sq_nonneg _) this

end
end SlabHeat3D
