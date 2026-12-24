import SlabHeat3D.M4DirSymStep

/-!
# M4: the realization of a symbol is bounded uniformly in the slab

directional.tex, eq:dir-S: "then a fixed `τ>0` so small that `I/2≤S≤3I/2`". This needs
`‖A_b(t)‖≤K` with `K` independent of the slab and of `t∈[0,T_0]`; with `‖H_b‖` and
`‖(B_1^{h_b})^*B_1^{h_b}‖` bounded (`bdH`, `driftCost`) a fixed `τ` then gives the two-sided bound.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem upRBlock_norm (Δ : Matrix I I ℝ) : ‖(fromBlocks 0 Δ 0 0 : Matrix J J ℝ)‖ ≤ ‖Δ‖ := by
  refine mat_norm_le_of _ (norm_nonneg _) fun x => ?_
  have e : (fromBlocks 0 Δ 0 0 : Matrix J J ℝ) *ᵥ x=Sum.elim (Δ *ᵥ (x ∘ Sum.inr)) (0 : I → ℝ) := by
    simp [fromBlocks_mulVec]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Function.comp]
  have q := mulVec_sq_le Δ (x ∘ Sum.inr)
  simp only [Function.comp] at q
  have s2 : 0 ≤ ∑ i,x (Sum.inl i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have : (∑ i : I,(0:ℝ)^2)=0 := by simp
  rw [this,add_zero]
  nlinarith [sq_nonneg ‖Δ‖]

theorem dnRBlock_norm (Δ : Matrix I I ℝ) : ‖(fromBlocks 0 0 0 Δ : Matrix J J ℝ)‖ ≤ ‖Δ‖ := by
  refine mat_norm_le_of _ (norm_nonneg _) fun x => ?_
  have e : (fromBlocks 0 0 0 Δ : Matrix J J ℝ) *ᵥ x=Sum.elim (0 : I → ℝ) (Δ *ᵥ (x ∘ Sum.inr)) := by
    simp [fromBlocks_mulVec]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Function.comp]
  have q := mulVec_sq_le Δ (x ∘ Sum.inr)
  simp only [Function.comp] at q
  have s2 : 0 ≤ ∑ i,x (Sum.inl i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have : (∑ i : I,(0:ℝ)^2)=0 := by simp
  rw [this,zero_add]
  nlinarith [sq_nonneg ‖Δ‖]

theorem fromBlocks_norm_le (A B C D : Matrix I I ℝ) :
    ‖(fromBlocks A B C D : Matrix J J ℝ)‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
  have e : (fromBlocks A B C D : Matrix J J ℝ)=fromBlocks A 0 0 0+fromBlocks 0 B 0 0+fromBlocks 0 0 C 0+
      fromBlocks 0 0 0 D := by simp [fromBlocks_add]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (upBlock_norm A) (upRBlock_norm B))) (lowBlock_norm C))) (dnRBlock_norm D))

theorem realMat_norm_le {U E O : Matrix I I ℝ} {u e : ℝ} (hU : ‖U‖ ≤ u) (hE : ‖E‖ ≤ e) (hO : ‖O‖ ≤ e) :
    ‖realMat U E O‖ ≤ 2*(u*u*e)+2*(u*e) := by
  have u0 := (norm_nonneg U).trans hU
  have e0 := (norm_nonneg E).trans hE
  have m2 : ∀ X Y : Matrix I I ℝ,∀ x y : ℝ,‖X‖ ≤ x → ‖Y‖ ≤ y → 0 ≤ x → ‖X*Y‖ ≤ x*y := fun X Y x y hx hy hx0 =>
    (l2_opNorm_mul _ _).trans (mul_le_mul hx hy (norm_nonneg _) hx0)
  have a1 := m2 _ _ _ _ (m2 _ _ _ _ hU hE u0) hU (by positivity)
  have a2 := m2 _ _ _ _ hU hO u0
  have a3 := m2 _ _ _ _ hO hU e0
  have a4 := m2 _ _ _ _ (m2 _ _ _ _ hU hU u0) hE (by positivity)
  have a5 := m2 _ _ _ _ (m2 _ _ _ _ hE hU e0) hU (by positivity)
  refine (fromBlocks_norm_le _ _ _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have := norm_add_le (U*U*E) (E*(U*U))
  simp only [← Matrix.mul_assoc] at this ⊢
  have q1 : u*e*u=u*u*e := by ring
  have q2 : e*u*u=u*u*e := by ring
  have q3 : e*u=u*e := by ring
  rw [q1] at a1; rw [q2] at a5; rw [q3] at a3
  linarith

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **The realization of a symbol is bounded uniformly** in the slab and in `t∈[0,T_0]`. -/
theorem sym_norm {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ KA : ℝ,0 ≤ KA ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    ∀ t ∈ Icc 0 T0,‖symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t‖ ≤ KA ∧
      ∀ i ∈ S,‖hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ KA := by
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  obtain ⟨C,hCd⟩ : ∃ x : ℝ,x=∑ i ∈ S,(C1 i+C3 i) := ⟨_,rfl⟩
  have hle : ∀ i ∈ S,C1 i ≤ C ∧ C3 i ≤ C := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => by have := hC1 j; have := hC3 j; positivity) hi
    have := hC1 i; have := hC3 i
    rw [hCd]; constructor <;> linarith
  have hC : 0 ≤ C := by rw [hCd]; exact sum_nonneg fun i _ => by have := hC1 i; have := hC3 i; positivity
  by_cases hA : 0 ≤ A
  swap
  · refine ⟨0,le_rfl,?_⟩
    intro n M _ ε hε hs heε hR fE fO hf t' ht'
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [symA,h]
    · exfalso; exact hA (ptsum_mass (hf i).1)
  obtain ⟨t,s,Q,Qi,AU,K1,KF,ht,hts,hQ,hQi,h11,h1F,hb⟩ := bare_consts hν
  obtain ⟨aU,haUd⟩ : ∃ x : ℝ,x=Q*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  obtain ⟨aq,haqd⟩ : ∃ x : ℝ,x=Qi*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  have haU : 0 ≤ aU := by rw [haUd]; positivity
  have haq : 0 ≤ aq := by rw [haqd]; positivity
  obtain ⟨KH,hKHd⟩ : ∃ x : ℝ,x=(1/2)*((2*(aU+1))*(2*(4*(C*(2*A))))*(2*(aU+1)))*4*(2*(2*aq)) := ⟨_,rfl⟩
  have hKH : 0 ≤ KH := by rw [hKHd]; positivity
  obtain ⟨AK,hAKd⟩ : ∃ x : ℝ,x=ν^2+3*e0*(1/ν^2)+12 := ⟨_,rfl⟩
  have hAK : 0 ≤ AK := by rw [hAKd]; positivity
  obtain ⟨N0,hN0d⟩ : ∃ x : ℝ,x=C*A := ⟨_,rfl⟩
  have hN0 : 0 ≤ N0 := by rw [hN0d]; positivity
  obtain ⟨N1,hN1d⟩ : ∃ x : ℝ,x=AK+1 := ⟨_,rfl⟩
  have hN1 : 0 ≤ N1 := by rw [hN1d]; positivity
  refine ⟨(S.card:ℝ)*(2*(N1*N1*N0)+2*(N1*N0)+KH),by positivity,?_⟩
  intro n M _ ε hε hs heε hR fE fO hf t' ht'
  obtain ⟨hUt,-,hiv,-,-,-⟩ := hb n M R
  have hn1 : (1:ℝ) ≤ n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  -- the Hartree root
  set v := hartreeProfile n M hν zero_le_one hε hs with hvd
  have hU : (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ=hartreeEnergyRoot n M hν zero_le_one hε hs :=
    root_symm hν zero_le_one hε hs
  have hK : hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs=
      hartreeMatrix ν 1 ε v := physical_energy_root_square hν zero_le_one hε hs
  have hvb : ∀ l,0<v l ∧ v l ≤ 1/ν^2 := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hKb' : ∀ l,(abs (ν^2+3*ε*v l))+12*1 ≤ AK := by
    intro l
    rw [abs_of_pos (by have := (hvb l).1; positivity),hAKd]
    have : 3*ε*v l ≤ 3*e0*(1/ν^2) :=
      mul_le_mul (by linarith only [heε]) (hvb l).2 (le_of_lt (hvb l).1) (by linarith only [he00])
    linarith only [this]
  have hKn : ‖hartreeMatrix ν 1 ε v‖ ≤ AK :=
    rc_norm hAK ⟨fun l => (hartree_row ν 1 ε zero_le_one v l).trans (hKb' l),
      fun u => (hartree_col ν 1 ε zero_le_one v u).trans (hKb' u)⟩
  have hUn : ‖hartreeEnergyRoot n M hν zero_le_one hε hs‖ ≤ N1 := by
    rw [hN1d]; exact sym_root_norm hU hK hKn
  refine ⟨?_,fun i hi => ?_⟩
  swap
  · obtain ⟨l1,l3⟩ := hle i hi
    obtain ⟨pE,pO⟩ := hf i
    have dc := (piece_slice (hc i).1 T0).1 t'
    have dd := (piece_slice (hc i).2 T0).1 t'
    have gEt := gm_clampF (n:=n) (fun x => (dc x).2)
      (fun x hx => ⟨((hB1 i t' ht' x hx).2.1).trans l1,((hB1 i t' ht' x hx).2.2).trans l1⟩) (ptsum_ndiff pE)
    have gOt := gm_clampF (n:=n) (fun x => (dd x).2)
      (fun x hx => ⟨((hB3 i t' ht' x hx).2.1).trans l3,((hB3 i t' ht' x hx).2.2).trans l3⟩) (ptsum_ndiff pO)
    have sEt := midK_sums gEt
    have sOt := midK_sums gOt
    have hHt := hcorr_norm (rc_decay _ hQ ht hUt) (rc_decay _ hQi ht hiv) ⟨sEt.1,sEt.2⟩ ⟨sOt.1,sOt.2⟩
    dsimp only at hHt
    rw [← haUd,← haqd,← hKHd] at hHt
    have hH : ‖hcorr (n:=n) (M:=M) ν (cX (c i) t') (cX (d i) t') (fE i) (fO i)‖ ≤ KH := by
      unfold hcorr
      convert hHt using 3
    have c1 : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    have : 0 ≤ 2*(N1*N1*N0)+2*(N1*N0) := by positivity
    nlinarith
  unfold symA
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨l1,l3⟩ := hle i hi
  obtain ⟨pE,pO⟩ := hf i
  have dc := (piece_slice (hc i).1 T0).1 t'
  have dd := (piece_slice (hc i).2 T0).1 t'
  have mem : ∀ x ∈ Icc (0:ℝ) 1,x ∈ Icc (-1:ℝ) 2 := fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have eE : midK n (fun x => c i (t',x)) (fE i)=midK n (fun y => 1*clampF (fun x => c i (t',x)) y) (fE i) :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq _ (mem x hx)]) (fE i)
  have eO : midK n (fun x => d i (t',x)) (fO i)=midK n (fun y => 1*clampF (fun x => d i (t',x)) y) (fO i) :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq _ (mem x hx)]) (fO i)
  rw [eE,eO]
  have gE := gm_clampF (n:=n) (fun x => (dc x).1)
    (fun x hx => ⟨((hB1 i t' ht' x hx).1).trans l1,((hB1 i t' ht' x hx).2.1).trans l1⟩) pE
  have gO := gm_clampF (n:=n) (fun x => (dd x).1)
    (fun x hx => ⟨((hB3 i t' ht' x hx).1).trans l3,((hB3 i t' ht' x hx).2.1).trans l3⟩) pO
  have sE := midK_sums gE
  have sO := midK_sums gO
  rw [← hN0d] at sE sO
  have hEn := rc_norm hN0 ⟨sE.1,sE.2⟩
  have hOn := rc_norm hN0 ⟨sO.1,sO.2⟩
  have r1 := realMat_norm_le hUn hEn hOn
  -- the correction
  have gEt := gm_clampF (n:=n) (fun x => (dc x).2)
    (fun x hx => ⟨((hB1 i t' ht' x hx).2.1).trans l1,((hB1 i t' ht' x hx).2.2).trans l1⟩) (ptsum_ndiff pE)
  have gOt := gm_clampF (n:=n) (fun x => (dd x).2)
    (fun x hx => ⟨((hB3 i t' ht' x hx).2.1).trans l3,((hB3 i t' ht' x hx).2.2).trans l3⟩) (ptsum_ndiff pO)
  have sEt := midK_sums gEt
  have sOt := midK_sums gOt
  have hHt := hcorr_norm (rc_decay _ hQ ht hUt) (rc_decay _ hQi ht hiv) ⟨sEt.1,sEt.2⟩ ⟨sOt.1,sOt.2⟩
  dsimp only at hHt
  rw [← haUd,← haqd,← hKHd] at hHt
  have hH : ‖hcorr (n:=n) (M:=M) ν (cX (c i) t') (cX (d i) t') (fE i) (fO i)‖ ≤ KH := by
    unfold hcorr
    convert hHt using 3
  refine (norm_add_le _ _).trans (add_le_add r1 ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have : 1/(n:ℝ) ≤ 1 := by rw [div_le_one (by linarith only [hn1])]; exact hn1
  have h0 := norm_nonneg (hcorr (n:=n) (M:=M) ν (cX (c i) t') (cX (d i) t') (fE i) (fO i))
  nlinarith

end
end SlabHeat3D
