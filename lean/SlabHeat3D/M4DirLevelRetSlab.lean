import SlabHeat3D.M4DirLevelFirst

/-!
# M4, le:dir-return second line on the slab

`ret2_small` with the concrete weights of `dir_transport_tenC`: `S_w=1+τ(\mathrm{symA}-C_nH_b+δ_bX)`,
`X=(B^{2R+4})^TB^{2R+4}`, read with the symmetrized weight `S_s`. The inputs are
`S_0=S_s+τC_nH_b`, `S_{00}=\mathrm{sym}(1+τ\,\mathrm{symA})` (`level_weights_alg`), the frozen comparison
`S00_frozen`, the weight change `hDe_slab` (`S_0-S_{00}=τδ_bX`) and the face form of `S_s-S_0`
(`level_weights_face`). With `τC_nK_H\le1` the norm bound `σ_b` and `K_c=1` do not depend on `δ_b`,
so `δ_b` is fixed by `|δ_b|C_δ\le ϑ` before `τ`; `T` is that of the insertion, with
`D(1+T)^{-1/6}\le τϑ/8` (`ret2_slab`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 8000000 in
/-- **The second line of one level on the slab.** -/
theorem ret2_slab {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0p : 0<e0) {ι : Type} [DecidableEq ι] (S : Finset ι)
    (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) {Am : ℝ} (hAm : 0 ≤ Am) :
    ∃ Cδ D : ℝ,0 ≤ Cδ ∧ 0 ≤ D ∧ ∀ {Cn : ℝ},0 ≤ Cn → ∀ {ϑ : ℝ},0<ϑ → ∀ {δb : ℝ},|δb| * Cδ ≤ ϑ →
    ∀ {τ : ℝ},0<τ → τ ≤ 1 → ∀ {T : ℝ},0 ≤ T → D*(1+T)^(-(1:ℝ)/6) ≤ τ*ϑ/8 → ∃ Rb N Nr0 : ℕ,∃ Cb ε1 : ℝ,0 ≤ Cb ∧ 0<ε1 ∧
      ∀ n ≥ N,∀ (M : ℕ) (_ : NeZero M),(n:ℝ) ≤ Am*M → ∀ {Nr : ℕ},Nr0 ≤ Nr → 2*Nr<n+1 → 2*Nr<M →
      ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
      (∀ i p x,fE i (-p) (-x)=fE i p x) → (∀ i p x,fO i (-p) (-x)=-fO i p x) →
      (∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
      ∀ t ∈ Set.Icc 0 T0,∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),ε ≤ ε1 →
      let U := hartreeEnergyRoot n M p zero_le_one hε hs
      let B := (energyDriftMatrix U)ᵀ
      ∀ {KH : ℝ} (Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Hbᵀ=Hb →
      (∀ x z : SlabCoord (Site n M) → ℝ,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) →
      ∀ (cb : ℕ → ℝ),(∀ l,|cb l| ≤ KH) → Hb=∑ l ∈ range (2*R0+3),cb l • faceHM B l → τ*Cn*KH ≤ 1 →
      let Sw := 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)))
      let Ss := (1/2:ℝ) • (Sw+Swᵀ)
      (Ss-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)).PosSemidef →
      ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss).PosSemidef →
      ∀ (i : ℕ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)),
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Ss h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Ss h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Ss (energyDriftMatrix U)ᵀ U i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
              (fun _ s k => jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),posJ (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        ∑ h,wLeg Ss h ((12*(τ*ϑ)) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+Cb • faceBand (n:=n) (M:=M) Rb) Z := by
  classical
  obtain ⟨K,KA,hK,hKA,frz⟩ := S00_frozen p he0p.le S T0 hc A R0
  obtain ⟨KA2,hKA2,hsym⟩ := sym_norm p he0p.le S T0 hc A R0
  obtain ⟨E,hE,Cd,hCd,hde⟩ := hDe_slab (e0:=e0) p hAm
  set Ch := ((ν^2+3*e0*(1/ν^2)+12)+3)^(2*(2*R0+4))*mixedCost44 ν Cd with hChd
  have hCh : 0 ≤ Ch := by
    have : 0 ≤ mixedCost44 ν Cd := (mixed_cost_pos hCd).le
    positivity
  set K' := K+S.card*KA with hK'd
  have hK' : 0 ≤ K' := by positivity
  set σb := 5/2+KA2+K'*(1+e0) with hσbd
  have hσb : 0 ≤ σb := by positivity
  obtain ⟨D,hD0,hsm0⟩ := ret2_small p S TE TO hT T0 hc R0 hA
  refine ⟨39*Ch*((1/ν)^2*σb)^2,D,by positivity,hD0,fun {Cn} hCn {ϑ} hϑ {δb} hδb {τ} hτ hτ1 {T} hT0 hTD => ?_⟩
  obtain ⟨Rb,N,Nr0,Cb,ε1,hCb,hε1,hsm⟩ :=
    hsm0 hK' hσb zero_le_one (2*R0+3) hτ hτ1 hϑ hT0 hTD
  refine ⟨Rb,max N (max ⌈T⌉₊ (2*R0+2)),Nr0,Cb,min ε1 (min E e0),hCb,lt_min hε1 (lt_min hE he0p),?_⟩
  intro n hn M _ hnM Nr hNr h1 h2 fE fO hPt hpE hpO hKL hfE hfO t ht ε hε hs hεε U B KH Hb hHT hHb cb hcb hHe hτK
    Sw Ss hlo hup i Z
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnT : T ≤ n := (Nat.le_ceil T).trans (by exact_mod_cast le_of_max_le_left (le_of_max_le_right hn))
  have hn1 : 2*R0+2 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hε1' : ε ≤ ε1 := hεε.trans (min_le_left _ _)
  have hεE : ε ≤ E := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεe : ε ≤ e0 := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR : 2*(R0+1)<n+1 := by omega
  set X := (B^(2*R0+4))ᵀ*B^(2*R0+4) with hXd
  have hXT : Xᵀ=X := by rw [hXd,transpose_mul,transpose_transpose]
  obtain ⟨e1,e2⟩ := level_weights_alg (A:=symA U ν S c d fE fO t) hHT hXT τ Cn δb
  have hKH : 0 ≤ KH := (abs_nonneg _).trans (hcb 0)
  -- the norms
  have hSsT : Ssᵀ=Ss := by
    show ((1/2:ℝ) • (Sw+Swᵀ))ᵀ=(1/2:ℝ) • (Sw+Swᵀ)
    rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
  have key : ∀ Q : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
      (Q-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)).PosSemidef →
      ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Q).PosSemidef →
      ∀ y,|bil Q y y| ≤ (3/2)*∑ a,y a^2 := by
    intro Q hl hu y
    have a := hl.dotProduct_mulVec_nonneg y
    have b := hu.dotProduct_mulVec_nonneg y
    rw [star_trivial,← bil_eq_dot,bil_sub,bil_smul,bil_one_eq] at a b
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (∑ a,y a^2)]
  have hSsb := key Ss hlo hup
  have hSs1 : ‖Ss‖ ≤ 3/2 := sym_norm_le hSsT (by norm_num) hSsb
  have hHb1 : ‖Hb‖ ≤ KH := sym_norm_le hHT hKH fun y => by
    have := hHb y y
    calc |bil Hb y y| ≤ (KH/2)*(∑ w,y w^2+∑ w,y w^2) := this
      _ = _ := by ring
  have hτCK : τ*Cn*KH ≤ 1 := hτK
  have hS0n : ‖Ss+(τ*Cn) • Hb‖ ≤ σb := by
    have q0 : ‖(τ*Cn) • Hb‖=τ*Cn*‖Hb‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [q0]
    have q1 := mul_le_mul_of_nonneg_left hHb1 (by positivity : 0 ≤ τ*Cn)
    have q2 : 0 ≤ K'*(1+e0) := by positivity
    linarith
  have hsA := (hsym n M ε hε hs hεe hR hPt t ht).1
  have hS00n : ‖(1/2:ℝ) • ((1+τ • symA U ν S c d fE fO t)+(1+τ • symA U ν S c d fE fO t)ᵀ)‖ ≤ 1+KA2 := by
    rw [transpose_add,transpose_one,transpose_smul]
    have e : (1/2:ℝ) • ((1+τ • symA U ν S c d fE fO t)+(1+τ • (symA U ν S c d fE fO t)ᵀ))=
        1+(τ/2) • (symA U ν S c d fE fO t+(symA U ν S c d fE fO t)ᵀ) := by
      ext a b; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h1n : ‖(1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤ 1 := opn_one_le
    have h2n : ‖symA U ν S c d fE fO t+(symA U ν S c d fE fO t)ᵀ‖ ≤ 2*KA2 := by
      refine (norm_add_le _ _).trans ?_
      rw [transpose_norm192]; linarith
    have : τ/2*‖symA U ν S c d fE fO t+(symA U ν S c d fE fO t)ᵀ‖ ≤ 1/2*(2*KA2) :=
      mul_le_mul (by linarith) h2n (norm_nonneg _) (by norm_num)
    linarith
  have hfz := frz n M ε hε hs hεe hR hPt hpE hpO t ht hτ.le
  have hnp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hfz' : ‖(1/2:ℝ) • ((1+τ • symA U ν S c d fE fO t)+(1+τ • symA U ν S c d fE fO t)ᵀ)-
      ∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ ≤ τ*(K'*(1/n+ε)) := by
    refine hfz.trans ?_
    have : (S.card:ℝ)*KA/n ≤ S.card*KA*(1/n+ε) := by
      rw [mul_add]; have : 0 ≤ (S.card:ℝ)*KA*ε := by positivity
      have e : (S.card:ℝ)*KA/n=S.card*KA*(1/n) := by ring
      linarith
    rw [hK'd]; nlinarith
  have hSgn : ‖∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ ≤ σb := by
    have := norm_sub_norm_le (∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r)
      ((1/2:ℝ) • ((1+τ • symA U ν S c d fE fO t)+(1+τ • symA U ν S c d fE fO t)ᵀ))
    rw [norm_sub_rev] at this
    have b1 : τ*(K'*(1/n+ε)) ≤ K'*(1+e0) := by
      have : 1/(n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hnp
      have : K'*(1/n+ε) ≤ K'*(1+e0) := mul_le_mul_of_nonneg_left (by linarith) hK'
      have : 0 ≤ K'*(1/n+ε) := by positivity
      nlinarith
    linarith
  -- the weight change
  have hDe := hde n M hnM ε hε hs hεE hεe hnT (τ*δb) (2*R0+4) e1
  have hm0 : 0 ≤ |τ*δb| * Ch := by positivity
  have hm0b : 39*(|τ*δb| * Ch)*((1/ν)^2*σb)^2 ≤ τ*ϑ := by
    rw [abs_mul,abs_of_pos hτ]
    have e : 39*(τ*|δb| * Ch)*((1/ν)^2*σb)^2=τ*(|δb| * (39*Ch*((1/ν)^2*σb)^2)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hδb hτ.le
  -- the face form
  have hface := level_weights_face (fun l => faceHM B l) hHe (τ*Cn)
  have hcb' : ∀ l,|-(τ*Cn*cb l)| ≤ 1 := fun l => by
    rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ τ*Cn)]
    exact (mul_le_mul_of_nonneg_left (hcb l) (by positivity)).trans hτCK
  have hSsP : Ss.PosSemidef := by
    have := hlo.add (PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/2))
    simpa using this
  exact hsm n hnN M ‹_› hNr h1 h2 hPt hKL hfE hfO t ht hSsP (Ss+(τ*Cn) • Hb) hσb le_rfl
    (hSs1.trans (by linarith [show 0 ≤ KA2+K'*(1+e0) by positivity])) hS0n hSgn _ hm0 hm0b
    (hS00n.trans (by linarith [show 0 ≤ K'*(1+e0) by positivity])) hε hs hε1' hfz' hDe
    (fun l => -(τ*Cn*cb l)) hcb' (e2.trans hface) i Z

end
end SlabHeat3D
