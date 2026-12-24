import SlabHeat3D.M4Ret2FrzQ

/-!
# M4, le:dir-return second line: the realization of the weight against the frozen form, summed

directional.tex, proof of le:dir-return: the realization `A_b(t)=\sum_i(\mathrm{realMat}\,U(\mathrm{midK}_{c_i}f_{E,i})
(\mathrm{midK}_{d_i}f_{O,i})+\frac1n h_i)` is, in norm and up to `K(1/n+ε)`, the frozen form
`\sum_i(P_{c_i}\,\mathrm{realMat}\,F(\mathrm{midK}_1f_{E,i})0+P_{d_i}\,\mathrm{realMat}\,F\,0(\mathrm{midK}_1f_{O,i}))` with the
cut position factors of `[b]` (`symA_frozen`): each term by `realMat_frozen`, the boundary correction by
`sym_norm`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The norm of the Hartree root, uniformly in `ε≤e_0`. -/
theorem root_norm_le {ν : ℝ} (hν : 0<ν) {e0 ε : ℝ} (he00 : 0 ≤ e0) (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (heε : ε ≤ e0) :
    ‖hartreeEnergyRoot n M hν zero_le_one hε hs‖ ≤ ν^2+3*e0*(1/ν^2)+12+1 := by
  set AK := ν^2+3*e0*(1/ν^2)+12
  have hAK : 0 ≤ AK := by positivity
  set v := hartreeProfile n M hν zero_le_one hε hs
  have hU : (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ=hartreeEnergyRoot n M hν zero_le_one hε hs :=
    root_symm hν zero_le_one hε hs
  have hK : hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs=
      hartreeMatrix ν 1 ε v := physical_energy_root_square hν zero_le_one hε hs
  have hvb : ∀ l,0<v l ∧ v l ≤ 1/ν^2 := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hKb' : ∀ l,(abs (ν^2+3*ε*v l))+12*1 ≤ AK := by
    intro l
    rw [abs_of_pos (by have := (hvb l).1; positivity)]
    have : 3*ε*v l ≤ 3*e0*(1/ν^2) :=
      mul_le_mul (by linarith only [heε]) (hvb l).2 (le_of_lt (hvb l).1) (by linarith only [he00])
    simp only [AK]; linarith only [this]
  have hKn : ‖hartreeMatrix ν 1 ε v‖ ≤ AK :=
    rc_norm hAK ⟨fun l => (hartree_row ν 1 ε zero_le_one v l).trans (hKb' l),
      fun u => (hartree_col ν 1 ε zero_le_one v u).trans (hKb' u)⟩
  exact sym_root_norm hU hK hKn

theorem midK_norm_gm {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) :
    ‖midK n c f‖ ≤ c0*F1 := by
  have hc0 := gm_c0 g
  have hF0 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (g.2.2.2.1 (Classical.arbitrary I))
  exact rc_norm (by positivity) (midK_sums g)

theorem gm_one {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) :
    GoodMid (n:=n) 0 1 R A (fun _ => 1) f :=
  ⟨fun x y => by simp,fun x => by simp,ptsum_range hf,fun v => (ptsum_l1 hf v).1,fun v => (ptsum_l1 hf v).2.1⟩

/-- **One term against the frozen form, with explicit rates**: `≤K_1ε+K_2/n`. -/
theorem term_frozen {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) {Lr tr : ℝ} (hLr : 0 ≤ Lr) (htr : 0<tr)
    (hFd : ∀ (n M : ℕ) [NeZero M] (i j : Site n M),|freeRoot n M hν i j| ≤ Lr*Real.exp (-tr*slabDistance i j))
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) {R : ℕ} (hn : 0<n) {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (heε : ε ≤ e0)
    {c d : ℝ → ℝ} {fE fO : ℤ → Face M → ℝ} (gc : GoodMid (n:=n) C C R A c fE) (gd : GoodMid (n:=n) C C R A d fO)
    (pE : PtSum A R fE) (pO : PtSum A R fO) :
    let u := ν^2+3*e0*(1/ν^2)+12+1
    let e := (C+1)*A
    let N3 := Lr*(2/tr)*(2*(1+1/(tr/2)))^3
    ‖realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n c fE) (midK n d fO)-
        (posJ c*realMat (freeRoot n M hν) (midK n (fun _ => 1) fE) 0+posJ d*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) fO))‖ ≤
      (3*(1/ν^2)/(2*ν))*(4*e*u+2*e)*ε+((C*R*A/2)*(4*u*u+4*u)+C*N3*(2*e*u+e))*(1/n) := by
  intro u e N3
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hu : 0 ≤ u := by positivity
  have he : 0 ≤ e := by positivity
  have hU := root_norm_le (n:=n) (M:=M) hν he00 hε hs heε
  have hF : ‖freeRoot n M hν‖ ≤ u := root_norm_le (n:=n) (M:=M) hν he00 le_rfl (zero_stiff hν) he00
  have hd := hroot_diff_norm (n:=n) (M:=M) (hν:=hν) (hε:=hε) (hs:=hs)
  have mc := midK_norm_gm gc
  have md := midK_norm_gm gd
  have m1 := midK_norm_gm (gm_one (n:=n) pE)
  have m2' := midK_norm_gm (gm_one (n:=n) pO)
  have le1 : C*A ≤ e := by simp only [e]; nlinarith
  have le2 : 1*A ≤ e := by simp only [e]; nlinarith
  have lip : ∀ {g : ℝ → ℝ} {f : ℤ → Face M → ℝ},GoodMid (n:=n) C C R A g f →
      ∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,|g x-g y| ≤ C*|x-y| := fun g _ _ _ _ => g.1 _ _
  have hmE := midK_left hC (lip gc) gc.2.2.1 hA gc.2.2.2.1 gc.2.2.2.2 hn
  have hmO := midK_left hC (lip gd) gd.2.2.1 hA gd.2.2.2.1 gd.2.2.2.2 hn
  have hqc := root_posMul (freeRoot n M hν) hLr htr (hFd n M) hC (lip gc) hn
  have hqd := root_posMul (freeRoot n M hν) hLr htr (hFd n M) hC (lip gd) hn
  have h := realMat_frozen hU hF hd (mc.trans le1) (md.trans le1) (m1.trans le2) (m2'.trans le2) hmE hmO
    (le_of_le_of_eq hqc (by ring : (C/n)*Lr*(2/tr)*(2*(1+1/(tr/2)))^3=C*N3*(1/n)))
    (le_of_le_of_eq hqd (by ring : (C/n)*Lr*(2/tr)*(2*(1+1/(tr/2)))^3=C*N3*(1/n)))
  refine h.trans (le_of_eq ?_)
  simp only [rootShiftC,u]
  field_simp
  ring

variable {ι : Type}

/-- **The realization of the weight against the frozen form** (proof of le:dir-return, second line):
`‖A_b(t)-\sum_i(P_{c_i}P_{E,i}+P_{d_i}P_{O,i})‖≤K(1/n+ε)` uniformly in `t∈[0,T_0]`. -/
theorem symA_frozen {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    ∀ t ∈ Icc 0 T0,‖symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-
      ∑ i ∈ S,(posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat (freeRoot n M hν) (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) (fO i)))‖ ≤
      K*(1/n+ε) := by
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  obtain ⟨C,hCd⟩ : ∃ x : ℝ,x=∑ i ∈ S,(C1 i+C3 i) := ⟨_,rfl⟩
  have hle : ∀ i ∈ S,C1 i ≤ C ∧ C3 i ≤ C := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => by have := hC1 j; have := hC3 j; positivity) hi
    have := hC1 i; have := hC3 i
    rw [hCd]; constructor <;> linarith
  have hC : 0 ≤ C := by rw [hCd]; exact sum_nonneg fun i _ => by have := hC1 i; have := hC3 i; positivity
  obtain ⟨KA,hKA0,hKA⟩ := sym_norm hν he00 S T0 hc A R
  obtain ⟨tr,htr,Lr,hLr,hdec⟩ := roots_decay215 hν
  have hFd : ∀ (n M : ℕ) [NeZero M] (i j : Site n M),|freeRoot n M hν i j| ≤ Lr*Real.exp (-tr*slabDistance i j) :=
    fun n M _ i j => (hdec n M le_rfl (zero_stiff hν) i j).1
  by_cases hA : 0 ≤ A
  swap
  · refine ⟨0,le_rfl,?_⟩
    intro n M _ ε hε hs heε hR fE fO hf t ht
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [symA,h]
    · exfalso; exact hA (ptsum_mass (hf i).1)
  set u := ν^2+3*e0*(1/ν^2)+12+1
  set e := (C+1)*A
  set N3 := Lr*(2/tr)*(2*(1+1/(tr/2)))^3
  set K1 := (3*(1/ν^2)/(2*ν))*(4*e*u+2*e)
  set K2 := (C*R*A/2)*(4*u*u+4*u)+C*N3*(2*e*u+e)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨(S.card:ℝ)*(K1+K2+KA),by positivity,?_⟩
  intro n M _ ε hε hs heε hR fE fO hf t ht
  have hn : 0<n := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hnr := (hKA n M ε hε hs heε hR hf t ht).2
  have each : ∀ i ∈ S,‖realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
      (midK n (fun x => d i (t,x)) (fO i))+(1/(n:ℝ)) • hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
      (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat (freeRoot n M hν) (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) (fO i)))‖ ≤
      (K1+K2+KA)*(1/n+ε) := by
    intro i hi
    obtain ⟨l1,l3⟩ := hle i hi
    obtain ⟨pE,pO⟩ := hf i
    have dc := (piece_slice (hc i).1 T0).1 t
    have dd := (piece_slice (hc i).2 T0).1 t
    have gc := gm_clampF (n:=n) (fun x => (dc x).1)
      (fun x hx => ⟨((hB1 i t ht x hx).1).trans l1,((hB1 i t ht x hx).2.1).trans l1⟩) pE
    have gd := gm_clampF (n:=n) (fun x => (dd x).1)
      (fun x hx => ⟨((hB3 i t ht x hx).1).trans l3,((hB3 i t ht x hx).2.1).trans l3⟩) pO
    have cl : ∀ (g : ℝ → ℝ),∀ x ∈ Icc (0:ℝ) 1,g x=1*clampF g x := fun g x hx => by
      rw [one_mul,clampF_eq g ⟨by linarith [hx.1],by linarith [hx.2]⟩]
    rw [midK_congr (cl _),midK_congr (cl (fun x => d i (t,x)))]
    have tf := term_frozen hν he00 hLr.le htr hFd hC hA hn hε hs heε gc gd pE pO
    dsimp only at tf
    have hh : ‖(1/(n:ℝ)) • hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ KA*(1/n) := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      have := hnr i hi
      have : 0 ≤ 1/(n:ℝ) := by positivity
      nlinarith
    set X := realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun y => 1*clampF (fun x => c i (t,x)) y) (fE i))
      (midK n (fun y => 1*clampF (fun x => d i (t,x)) y) (fO i))
    set Y := posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat (freeRoot n M hν) (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) (fO i))
    set H := (1/(n:ℝ)) • hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)
    have e1 : X+H-Y=(X-Y)+H := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : 0 ≤ 1/(n:ℝ) := by positivity
    have : K1*ε+K2*(1/n)+KA*(1/n) ≤ (K1+K2+KA)*(1/n+ε) := by nlinarith
    simp only [K1,K2,u,e,N3] at this ⊢
    linarith
  unfold symA
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ S,_ ≤ ∑ i ∈ S,(K1+K2+KA)*(1/n+ε) := sum_le_sum each
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end
end SlabHeat3D
