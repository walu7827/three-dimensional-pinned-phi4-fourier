import SlabHeat3D.M4SrcWork

/-!
# M4: le:gr-sum on the slab (the level inequalities of the summed rescaled tensors)

growing.tex, proof of le:gr-sum: "The work of the insertions at level `i` is `-A_i` up to
`δ_1j_iN_i` by the last line of Lemma gr-loc, and the descent from level `i+1` is `A_i` up to
the same error by the third line. […] Summing with weights `[(1-δ_1)/(1+δ_1)]^i∈[1/2,1]` and
integrating in time gives the last display."

`gr_sum_levels_le` is `gr_sum_levels_fn` with the per-level inputs required only at the levels
used (`i≤m`, rises `i<m`). `gr_sum_slab` applies it to the slab recursion in the factorial norm
(`w_i=√((2i+4)!)`), with `A_i=b_0⟨Ẑ_i,Λ_{[j_i]}Ẑ_i⟩`: the source work is `src_work`, the rise work
`rise_sharp`, the dissipation `levGen_dis`; the relative forms of the third and fourth lines
of le:gr-loc (`loc3_form`, `ins_form`) and the additive errors enter as hypotheses on `δ` and `η`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FiniteMin
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0) (P : ℕ)

/-- `gr_sum_level` with the inputs at the level `i` only. -/
theorem gr_sum_level_at (s : ℕ → ℝ) (Aw : ℕ → ℝ → ℝ) (χ : ℝ → ℝ) {Cχ δ η : ℝ} (r : ℝ)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ -s i*‖v‖^2)
    (hsrc : inner ℝ (sumZ A Pc Rs b0 src P 0 r) (src r) ≤ Cχ*χ r^2+η) (i : ℕ)
    (hrise : ∀ k,i=k+1 → inner ℝ (sumZ A Pc Rs b0 src P (k+1) r) (Rs k (sumZ A Pc Rs b0 src P k r)) ≤ (1+δ)*Aw k r+η)
    (hins : b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (sumZ A Pc Rs b0 src P i r)) ≤ -(1-δ)*Aw i r+η)
    (hlast : |b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η) :
    (2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r))/2+
        s i*‖sumZ A Pc Rs b0 src P i r‖^2+(1-δ)*Aw i r ≤
      (1+δ)*(if i=0 then 0 else Aw (i-1) r)+(if i=0 then Cχ*χ r^2 else 0)+3*η := by
  rcases i with _|i
  · rw [sumD_zero]
    simp only [inner_add_right,inner_smul_right,map_sub,inner_sub_right,if_true]
    have := hdis 0 (sumZ A Pc Rs b0 src P 0 r)
    have := neg_abs_le (b0*inner ℝ (sumZ A Pc Rs b0 src P 0 r) (Pc 0 (recZ A Pc Rs b0 src 0 P r)))
    nlinarith
  · rw [sumD_succ]
    simp only [inner_add_right,inner_smul_right,map_sub,inner_sub_right,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    have := hdis (i+1) (sumZ A Pc Rs b0 src P (i+1) r)
    have := hrise i rfl
    have := neg_abs_le (b0*inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Pc (i+1) (recZ A Pc Rs b0 src (i+1) P r)))
    nlinarith

/-- One level of le:gr-sum integrated over `[0,B]`. -/
theorem level_int {N N' Aa Ab f : ℝ → ℝ} {s δ B : ℝ} (hN : ∀ r,HasDerivAt N (N' r) r) (hN0 : N 0=0)
    (hNn : ∀ r,0 ≤ N r) (hAa : Continuous Aa) (hAb : Continuous Ab) (hf : Continuous f) (hB : 0 ≤ B)
    (hineq : ∀ r ∈ Icc 0 B,N' r/2+s*N r+(1-δ)*Aa r ≤ (1+δ)*Ab r+f r) :
    s*(∫ u in (0)..B,N u)+(1-δ)*(∫ u in (0)..B,Aa u) ≤ (1+δ)*(∫ u in (0)..B,Ab u)+∫ u in (0)..B,f u := by
  have hNc : Continuous N := continuous_iff_continuousAt.mpr fun r => (hN r).continuousAt
  let G : ℝ → ℝ := fun r => N r/2+s*(∫ u in (0)..r,N u)+(1-δ)*(∫ u in (0)..r,Aa u)-
    ((1+δ)*(∫ u in (0)..r,Ab u)+∫ u in (0)..r,f u)
  have hG : ∀ r,HasDerivAt G (N' r/2+s*N r+(1-δ)*Aa r-((1+δ)*Ab r+f r)) r := fun r =>
    ((((hN r).div_const 2).add ((hNc.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul s)).add
      ((hAa.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul (1-δ))).sub
      (((hAb.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul (1+δ)).add
        (hf.integral_hasStrictDerivAt 0 r).hasDerivAt)
  have anti : AntitoneOn G (Icc 0 B) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 B)
      (continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt).continuousOn
      (fun r _ => (hG r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hG r).deriv]
    linarith [hineq r (Ioo_subset_Icc_self hr)]
  have h := anti ⟨le_refl 0,hB⟩ ⟨hB,le_refl B⟩ hB
  have e0 : G 0=0 := by simp [G,hN0]
  rw [e0] at h
  simp only [G] at h
  linarith [hNn B]

/-- **le:gr-sum, last display**, with the inputs only at the levels `i≤m` (rises `i<m`). -/
theorem gr_sum_levels_le {src : ℝ → E 0} (hs : Continuous src) (s : ℕ → ℝ) (Aw : ℕ → ℝ → ℝ) (χ η : ℝ → ℝ)
    {Cχ δ B : ℝ} (m : ℕ) (hχ : Continuous χ) (hηc : Continuous η) (hs0 : ∀ i,0 ≤ s i) (hA : ∀ i r,0 ≤ Aw i r)
    (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : ∀ r,0 ≤ η r) (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ -s i*‖v‖^2)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (sumZ A Pc Rs b0 src P 0 r) (src r) ≤ Cχ*χ r^2+η r)
    (hrise : ∀ r ∈ Icc 0 B,∀ i < m,inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Rs i (sumZ A Pc Rs b0 src P i r)) ≤
      (1+δ)*Aw i r+η r)
    (hins : ∀ r ∈ Icc 0 B,∀ i ≤ m,b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (sumZ A Pc Rs b0 src P i r)) ≤
      -(1-δ)*Aw i r+η r)
    (hlast : ∀ r ∈ Icc 0 B,∀ i ≤ m,|b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η r)
    (hB : 0 ≤ B) (hAc : ∀ i,Continuous (Aw i)) :
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖sumZ A Pc Rs b0 src P i r‖^2+2*s i*∫ u in (0)..r,‖sumZ A Pc Rs b0 src P i u‖^2) ≤
      4*(Cχ*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η u)) ∧
    ∀ i,1 ≤ i → i ≤ m → s i*(∫ u in (0)..B,‖sumZ A Pc Rs b0 src P i u‖^2)+(1-δ)*(∫ u in (0)..B,Aw i u) ≤
      (1+δ)*(∫ u in (0)..B,Aw (i-1) u)+∫ u in (0)..B,3*η u := by
  refine ⟨?_,fun i hi1 him => ?_⟩
  swap
  · refine level_int (N:=fun r => ‖sumZ A Pc Rs b0 src P i r‖^2)
      (N':=fun r => 2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r))
      (fun r => (sumZ_deriv A Pc Rs b0 P hs i r).norm_sq) (by simp [sumZ,recZ_zero]) (fun r => sq_nonneg _)
      (hAc i) (hAc (i-1)) (continuous_const.mul hηc) hB fun r hr => ?_
    have h := gr_sum_level_at A Pc Rs b0 src P s Aw χ r hdis (hsrc r hr) i
      (fun k hk => hrise r hr k (by omega)) (hins r hr i him) (hlast r hr i him)
    have hi0 : i ≠ 0 := by omega
    simp only [hi0,if_false,add_zero] at h
    linarith
  refine level_sum_bound_fn m (fun i r => ‖sumZ A Pc Rs b0 src P i r‖^2)
    (fun i r => 2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)) Aw s χ
    (fun r => 3*η r) (fun i r => (sumZ_deriv A Pc Rs b0 P hs i r).norm_sq) (fun i => ?_) hA (fun i r => sq_nonneg _)
    hs0 hχ (continuous_const.mul hηc) hδ0 hδ1 (fun r => by linarith [hη r]) hw
    (fun i hi r hr => gr_sum_level_at A Pc Rs b0 src P s Aw χ r hdis (hsrc r hr) i
      (fun k hk => hrise r hr k (by omega)) (hins r hr i hi) (hlast r hr i hi))
  simp [sumZ,recZ_zero]

end FiniteMin

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The rescaled summed tensor `Ẑ_i=w_iZ_i`. -/
def scSum (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) : Ten J (2*i+4) :=
  facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r

/-- The rescaled last insertion term `w_iZ_{i,P}`. -/
def scRec (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (i P : ℕ) (r : ℝ) : Ten J (2*i+4) :=
  facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r

/-- The small part of the source work (`src_work`). -/
def srcSmall (ν C : ℝ) (G : Ten J 2) (b0 r Lχ Cχ : ℝ) (P : ℕ) (Sa : ℝ) : ℝ :=
  2*‖G‖*(abs b0*srcK ν C G*(13/12*(1+n*r)^((12:ℝ)/13))*
    (Lχ/n+∑ m ∈ range P,(((1+3:ℕ):ℝ)*Sa)^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))

/-- **le:gr-sum on the slab.** For the slab recursion with source `χ(r)nε𝖱G` in the factorial
norm, with `A_i=b_0⟨Ẑ_i,Λ_{[j_i]}Ẑ_i⟩`: if the third line of le:gr-loc holds at the levels
`i<m` with relative error `δ` and remainder `η_L`, the fourth (insertion work, `𝒫=grP`) at
`i≤m` with relative error `δ` and remainder `η_I`, and the descent errors `e_{i,l}`, the
remainders, the small source term and the last insertion are at most `η(r)`, then
`∑_{i≤m}(‖Ẑ_i(r)‖²+2s_i∫_0^r‖Ẑ_i‖²)≤4(C_χ∫_0^rχ²+3(m+1)∫_0^rη)`, `C_χ=26‖G‖|b_0|K`. -/
theorem gr_sum_slab (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P m : ℕ)
    {C Lχ Cχ Tst B T δ : ℝ} (hb0 : b0=n*ε^2) (hsc : ∀ i,0 ≤ sc i) (hc : 0<C) (hT : 0 ≤ T)
    (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hTst : n*B+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Icc 0 B,|χ u| ≤ Cχ)
    (η : ℝ → ℝ) (hηc : Continuous η) (hη0 : ∀ r,0 ≤ η r)
    (e : ℕ → ℕ → ℝ → ℝ) (ηL ηI : ℕ → ℝ → ℝ)
    (hE : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) (i+1) l r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i l r)‖ ≤
        e i l r)
    (hloc : ∀ r ∈ Icc 0 B,∀ i < m,
      inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (cSum (j:=2*i+4) ((6:ℝ) • ∫ t in Icc (0:ℝ) T,EulerSum.returnMatrix203 U t)
          (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)) ≤
      (1+δ)*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r))+
        ηL i r)
    (hins : ∀ r ∈ Icc 0 B,∀ i ≤ m,
      b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (grP U H a τ z (2*i+4) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)) ≤
      -(1-δ)*(b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)))+
        ηI i r)
    (hηr : ∀ r ∈ Icc 0 B,∀ i < m,b0*ηL i r+facW i*(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r‖*
      ∑ l ∈ range (P+1),e i l r) ≤ η r)
    (hηi : ∀ r ∈ Icc 0 B,∀ i ≤ m,ηI i r ≤ η r)
    (hηs : ∀ r ∈ Icc 0 B,abs (χ r)*srcSmall ν C G b0 r Lχ Cχ P (∑ ν',|a ν'|) ≤ η r)
    (hlast : ∀ r ∈ Icc 0 B,∀ i ≤ m,
      |b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (grP U H a τ z (2*i+4) (scRec hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i P r))| ≤ η r)
    (hB : 0 ≤ B) :
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r‖^2+
        2*sc i*∫ u in (0)..r,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i u‖^2) ≤
      4*((2*‖G‖*(abs b0*srcK ν C G*13))*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η u)) ∧
    ∀ i,1 ≤ i → i ≤ m → sc i*(∫ u in (0)..B,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i u‖^2)+
      (1-δ)*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i u))) ≤
      (1+δ)*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η u := by
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G
  set A := fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1
  set Pc := fun i => grP U H a τ z (2*i+4)
  set Rs' := fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))
  set src' := fun r => facW 0 • (χ r • S0)
  set Rs := fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)
  set src := fun r => χ r • S0
  have hw0 : ∀ i,facW i ≠ 0 := fun i => (facW_pos i).ne'
  have hsS : ∀ i r,sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r=
      scSum hν hε hs b0 H sc a τ z χ S0 P i r := fun i r =>
    sumZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P facW hw0 i r
  have hsR : ∀ i r,recZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' i P r=
      scRec hν hε hs b0 H sc a τ z χ S0 i P r := fun i r =>
    recZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src facW hw0 i P r
  obtain ⟨cl,hcl,hlo⟩ := lam_lower hν
  set Aw : ℕ → ℝ → ℝ := fun i r => b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ S0 P i r)
    (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ S0 P i r))
  have hA : ∀ i r,0 ≤ Aw i r := fun i r => by
    have := hlo n M (scSum hν hε hs b0 H sc a τ z χ S0 P i r)
    have : 0 ≤ cl*((2*i+4:ℕ):ℝ)*‖scSum hν hε hs b0 H sc a τ z χ S0 P i r‖^2 := by positivity
    exact mul_nonneg hb (by linarith)
  have hsrcc : Continuous src' := continuous_const.smul (hχ.smul continuous_const)
  have hZc : ∀ i,Continuous fun u => scSum hν hε hs b0 H sc a τ z χ S0 P i u := fun i => by
    have e : (fun u => scSum hν hε hs b0 H sc a τ z χ S0 P i u)=
        fun u => sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i u := funext fun u => (hsS i u).symm
    rw [e]
    exact continuous_iff_continuousAt.mpr fun u =>
      (sumZ_deriv (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 P hsrcc i u).continuousAt
  have hAc : ∀ i,Continuous (Aw i) := fun i =>
    continuous_const.mul ((hZc i).inner ((cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν)).continuous.comp (hZc i)))
  have key := FiniteMin.gr_sum_levels_le (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 P hsrcc sc Aw χ η
    (Cχ:=2*‖G‖*(abs b0*srcK ν C G*13)) m hχ hηc hsc hA hδ0 hδ1 hη0 hw
    (fun i v => levGen_dis hν hε hs hn (2*i+4) (Nat.cast_nonneg n) (sc i) v)
    (fun r hr => by
      rw [hsS]
      have h := src_work hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P (C:=C) (r:=r) (Lχ:=Lχ)
        (Cχ:=Cχ) (Tst:=Tst) hb0 (hsc 0) hc hr.1
        (by have : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg n)
            linarith) decay hL (hLip r hr) (fun u hu => hCχ u ⟨hu.1,hu.2.trans hr.2⟩)
      have h2 := hηs r hr
      simp only [srcSmall] at h2
      refine h.trans ?_
      simp only [scSum] at *
      nlinarith [abs_nonneg (χ r)])
    (fun r hr i hi => by
      have h : inner ℝ (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P (i+1) r)
          (Rs' i (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)) ≤
          (1+δ)*(b0*inner ℝ (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)
            (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)))+
          (b0*ηL i r+facW i*(‖sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r‖*∑ l ∈ range (P+1),e i l r)) :=
        rise_sharp hν hε hs b0 H sc a τ z χ S0 P i r hT hb (fun l => e i l r) (hE r hr i hi) (hloc r hr i hi)
      rw [hsS (i+1) r,hsS i r] at h ⊢
      have h1 := hηr r hr i hi
      have : (1+δ)*(b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ S0 P i r)))=(1+δ)*Aw i r := rfl
      exact h.trans (by linarith))
    (fun r hr i hi => by
      rw [hsS]
      have := hins r hr i hi
      have := hηi r hr i hi
      simp only [Aw]
      linarith)
    (fun r hr i hi => by rw [hsS,hsR]; exact hlast r hr i hi) hB hAc
  simp only [hsS] at key
  exact key

end

end SlabHeat3D
