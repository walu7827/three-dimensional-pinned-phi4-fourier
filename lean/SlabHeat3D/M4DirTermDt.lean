import SlabHeat3D.M4DirTermInst

/-!
# M4: the zeroth-order readout of one symbol term at the Hartree root

directional.tex, the realization and le:dir-transport (`-∂_tS`): for one term
`c(x)Ω^2E(k)+d(x)ΩO(k)` the realization `A^U(E,O)` at the Hartree root is the symmetric product of the
position factors with the frozen periodic symbol, up to `K_0(1/n+ε+δ)` and a face weight
`K_f(1+1/δ)e^{-σd}`: `zero_bare` (bare root) and `zero_swap` (root change, `O(ε)` and face band)
with all hypotheses discharged from the data.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The square of an exponentially decaying matrix decays at half the rate. -/
theorem sq_decay (W : Matrix I I ℝ) {Q s : ℝ} (hQ : 0 ≤ Q) (hs : 0<s)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) (i j : I) :
    |(W*W) i j| ≤ Q*(Q*(2*(1+1/((s/2)/2)))^3)*Real.exp (-(s/2)*torusSteps i j) := by
  rw [mul_apply]
  have pt : ∀ k,(abs (W i k*W k j)) ≤ Q*(Q*Real.exp (-(s/2)*torusSteps i k))*Real.exp (-(s/2)*torusSteps i j) := by
    intro k
    rw [abs_mul]
    have h1 := hW i k; have h2 := hW k j
    have tri : (torusSteps i j:ℝ) ≤ torusSteps i k+torusSteps k j := by exact_mod_cast torusSteps_tri i k j
    have e : Real.exp (-s*torusSteps i k)*Real.exp (-s*torusSteps k j) ≤
        Real.exp (-(s/2)*torusSteps i k)*Real.exp (-(s/2)*torusSteps i j) := by
      rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : (0:ℝ) ≤ torusSteps i k := Nat.cast_nonneg _
      have : (0:ℝ) ≤ torusSteps k j := Nat.cast_nonneg _
      nlinarith
    calc (abs (W i k))*(abs (W k j)) ≤ (Q*Real.exp (-s*torusSteps i k))*(Q*Real.exp (-s*torusSteps k j)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _=Q*Q*(Real.exp (-s*torusSteps i k)*Real.exp (-s*torusSteps k j)) := by ring
      _ ≤ Q*Q*(Real.exp (-(s/2)*torusSteps i k)*Real.exp (-(s/2)*torusSteps i j)) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _=_ := by ring
  have hr := row_exp_sum (fun a b : I => Q*Real.exp (-(s/2)*torusSteps a b)) (Q:=Q) (t:=s/2) hQ (by positivity)
    (fun a b => by rw [abs_of_nonneg (mul_nonneg hQ (Real.exp_pos _).le)]) i
  have hr' : ∑ k : I,Q*Real.exp (-(s/2)*torusSteps i k) ≤ Q*(2*(1+1/((s/2)/2)))^3 := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) hr
    rw [abs_of_nonneg (by positivity)]
  calc |∑ k,W i k*W k j| ≤ ∑ k,(abs (W i k*W k j)) := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k,Q*(Q*Real.exp (-(s/2)*torusSteps i k))*Real.exp (-(s/2)*torusSteps i j) := sum_le_sum fun k _ => pt k
    _=Q*(∑ k,Q*Real.exp (-(s/2)*torusSteps i k))*Real.exp (-(s/2)*torusSteps i j) := by
        rw [← sum_mul,← mul_sum]
    _ ≤ _ := by
        have : 0 ≤ Real.exp (-(s/2)*torusSteps i j) := (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hQ) this

/-- The norm of a symmetric square root. -/
theorem sym_root_norm {X : Type} [Fintype X] [DecidableEq X] {U K : Matrix X X ℝ} (hU : Uᵀ=U) (hK : U*U=K)
    {a : ℝ} (ha : ‖K‖ ≤ a) : ‖U‖ ≤ a+1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial,hU,hK] at h
  have h0 := norm_nonneg U
  nlinarith

theorem crep_neg_abs (a : Fin (n+1)) : (abs (crep (-a)))=(abs (crep a)) := by
  unfold crep
  rcases Nat.eq_zero_or_pos a.val with h0 | h0
  · have : a=0 := Fin.ext h0
    subst this; simp
  · have hv : (-a).val=n+1-a.val := by
      rw [Fin.neg_def]
      exact Nat.mod_eq_of_lt (by omega)
    have ha := a.isLt
    rw [hv]
    split_ifs with h1 h2 h2 <;> push_cast [Nat.cast_sub ha.le] at * <;>
      first | omega | (rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)] ; omega) |
        (rw [abs_of_nonpos (by omega),abs_of_nonneg (by omega)]; omega) |
        (rw [abs_of_nonneg (by omega),abs_of_nonpos (by omega)]; omega) |
        (rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega)

/-- The periodic kernel of a point sum, with its transpose, is good for `zero_bare`. -/
theorem pgood_pt {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) {t : ℝ} (ht : 0<t) :
    PGood (n:=n) (M:=M) t A (Real.exp (t/2*R)*A) (perK (wrapP f)) ∧
      PGood (n:=n) (M:=M) t A (Real.exp (t/2*R)*A) (perK (wrapP f))ᵀ := by
  have w := perK_rows (gw_pt (n:=n) hf)
  have hr := ptsum_range hf
  have hg : ∀ d : I,(R:ℤ)<(abs (crep d.1)) → wrapP f d=0 := fun d hd => hr (crep d.1) d.2 hd
  have hg' : ∀ d : I,(R:ℤ)<(abs (crep d.1)) → (fun d => wrapP f (-d)) d=0 := by
    intro d hd
    have : (-d).1=-d.1 := rfl
    exact hr _ _ (by rw [this,crep_neg_abs]; exact hd)
  refine ⟨⟨w.1,fun u => rho0_perK ht _ hg w.2 u⟩,⟨fun l => ?_,fun u => ?_⟩⟩
  · rw [perK_transpose]
    refine le_trans (le_of_eq ?_) (w.2 l)
    refine sum_congr rfl fun u _ => ?_
    simp [perK]
  · rw [perK_transpose]
    refine rho0_perK ht _ hg' (fun u => le_trans (le_of_eq ?_) (w.1 u)) u
    refine sum_congr rfl fun l _ => ?_
    simp [perK]

theorem wsum_eW (t α β : ℝ) (y : J → ℝ) :
    wsum (eW (n:=n) (M:=M) t α β) y=α*wsum (fun _ => 1) y+β*wsum (fun l => Real.exp (-(t/2)*depthR l)) y := by
  rw [← wsum_cmul,← wsum_cmul,← wsum_add']; congr 1; funext l; simp [eW]

theorem wsum_depth_face {σ t : ℝ} (hσ : σ ≤ t/2) (y : J → ℝ) :
    wsum (fun l => Real.exp (-(t/2)*depthR l)) y ≤ wsum (faceWt (n:=n) (M:=M) σ) y :=
  wsum_mono' (fun l => depth_face_le hσ l) y

set_option maxHeartbeats 4000000 in
/-- **The zeroth-order readout of one symbol term at the Hartree root** (directional.tex, realization:
`[a]_i` and `A_a` differ by `η_*`, "because the kernels can be moved past position multipliers and the
slab changed as in le:gr-loc, at the cost of the face band and of `O(ε)`"). -/
theorem readout_term {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (C A : ℝ) (R : ℕ) :
    ∃ σ K0 Kf : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧
    ∀ {δ : ℝ},0<δ → ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {g g1 h h1 : ℝ → ℝ},(∀ x,HasDerivAt g (g1 x) x) → (∀ x,HasDerivAt h (h1 x) x) →
      (∀ x ∈ Icc (-1:ℝ) 2,|g x| ≤ C ∧ |g1 x| ≤ C ∧ |h x| ≤ C ∧ |h1 x| ≤ C) →
    ∀ {fE fO : ℤ → Face M → ℝ},PtSum A R fE → PtSum A R fO →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let τE : SlabGrid n M × Bool → ℂ := fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1
    let τO : SlabGrid n M × Bool → ℂ := fun β =>
      -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1)
    ∀ y : SlabCoord (Site n M) → ℝ,
      |bil (realMat U (midK n g fE) (midK n h fO)) y y-
        bil ((1/2:ℝ) • (posJ (fun y => 1*clampF g y)*polMat τE+polMat τE*posJ (fun y => 1*clampF g y))+
          (1/2:ℝ) • (posJ (fun y => 1*clampF h y)*polMat τO+polMat τO*posJ (fun y => 1*clampF h y))) y y| ≤
      K0*(1/n+ε+δ)*wsum (fun _ => 1) y+Kf*(1+1/δ)*wsum (faceWt σ) y := by
  by_cases hAC : 0 ≤ A ∧ 0 ≤ C
  swap
  · refine ⟨1,0,0,one_pos,le_rfl,le_rfl,?_⟩
    intro δ hδ n M _ ε hε hs he hR g g1 h h1 dg dh hC fE fO pE pO
    exfalso; exact hAC ⟨ptsum_mass pE,(abs_nonneg _).trans (hC 0 (by norm_num)).1⟩
  obtain ⟨hA0,hC0⟩ := hAC
  obtain ⟨t,s,Q,Qi,AU,K1,KF,ht,hts,hQ,hQi,h11,h1F,hb⟩ := bare_consts hν
  obtain ⟨sf,hsf,Lf,hLf,hX⟩ := face_root_exp hν
  have hs0 : 0<s := lt_of_lt_of_le ht hts
  -- the rate and the constants
  obtain ⟨t',ht'd⟩ : ∃ x : ℝ,x=min (s/2) (2*sf) := ⟨_,rfl⟩
  have ht'0 : 0<t' := by rw [ht'd]; exact lt_min (by linarith only [hs0]) (by linarith only [hsf])
  have ht's2 : t' ≤ s/2 := by rw [ht'd]; exact min_le_left _ _
  have ht's : t' ≤ s := by linarith only [ht's2,hs0]
  have htf : t'/2 ≤ sf := by have : t' ≤ 2*sf := by rw [ht'd]; exact min_le_right _ _
                             linarith only [this]
  obtain ⟨Q2,hQ2d⟩ : ∃ x : ℝ,x=max Q (Q*(Q*(2*(1+1/((s/2)/2)))^3)) := ⟨_,rfl⟩
  have hQ2 : 0 ≤ Q2 := by rw [hQ2d]; exact le_max_of_le_left hQ
  obtain ⟨AK,hAKd⟩ : ∃ x : ℝ,x=ν^2+3*e0*(1/ν^2)+12 := ⟨_,rfl⟩
  have hAK : 0 ≤ AK := by rw [hAKd]; positivity
  obtain ⟨aU,haUd⟩ : ∃ x : ℝ,x=Q*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  have haU : 0 ≤ aU := by rw [haUd]; positivity
  obtain ⟨N0,hN0d⟩ : ∃ x : ℝ,x=C*A := ⟨_,rfl⟩
  have hN0 : 0 ≤ N0 := by rw [hN0d]; positivity
  obtain ⟨N1,hN1d⟩ : ∃ x : ℝ,x=AK+1+aU := ⟨_,rfl⟩
  have hN1 : 0 ≤ N1 := by rw [hN1d]; positivity
  obtain ⟨m,hmd⟩ : ∃ x : ℝ,x=mvC Q s t' := ⟨_,rfl⟩
  have hm : 1 ≤ m := by rw [hmd]; exact one_le_mvC _ _ _
  obtain ⟨q,hqd⟩ : ∃ x : ℝ,x=Q2*(2*(1+1/(t'/2)))^3*max (A*(Real.exp (t'/2*R)*A)) 1 := ⟨_,rfl⟩
  have hq : 0 ≤ q := by rw [hqd]; exact mul_nonneg (by positivity) (le_max_of_le_right zero_le_one)
  have hfC := faceC_pos hsf
  obtain ⟨K0,hK0d⟩ : ∃ x : ℝ,x=3*(3*(1/ν^2)/(2*ν))*(1+N1^2+(N0*(N1+1))^2)+3*(Lf*faceC sf*(N0*(N1+1))^2)+
    2*(m^2*(C*R*A/2)+m*(C*q*(2/t'))) := ⟨_,rfl⟩
  obtain ⟨Kf,hKfd⟩ : ∃ x : ℝ,x=3*(Lf*faceC sf*m)+2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q))) := ⟨_,rfl⟩
  have hK0 : 0 ≤ K0 := by rw [hK0d]; positivity
  have hKf : 0 ≤ Kf := by rw [hKfd]; positivity
  refine ⟨t'/2,K0,Kf,by linarith only [ht'0],hK0,hKf,?_⟩
  intro δ hδ n M _ ε hε hs heε hR g g1 h h1 dg dh hC fE fO pE pO
  dsimp only
  intro y
  obtain ⟨hUt,hUs,hi,hAUr,hK1r,hKFr⟩ := hb n M R
  have hn1 : (1:ℝ) ≤ n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  have hn0 : (0:ℝ)<n := by linarith only [hn1]
  -- the kernels
  have mem : ∀ x ∈ Icc (0:ℝ) 1,x ∈ Icc (-1:ℝ) 2 := fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have eE : midK n g fE=midK n (fun y => 1*clampF g y) fE :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq g (mem x hx)]) fE
  have eO : midK n h fO=midK n (fun y => 1*clampF h y) fO :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq h (mem x hx)]) fO
  rw [eE,eO]
  have gE := gm_clampF (n:=n) dg (fun x hx => ⟨(hC x hx).1,(hC x hx).2.1⟩) pE
  have gO := gm_clampF (n:=n) dh (fun x hx => ⟨(hC x hx).2.2.1,(hC x hx).2.2.2⟩) pO
  have sE := midK_sums gE
  have sO := midK_sums gO
  rw [← hN0d] at sE sO
  obtain ⟨PE,PE'⟩ := pgood_pt (n:=n) (M:=M) pE ht'0
  obtain ⟨PO,PO'⟩ := pgood_pt (n:=n) (M:=M) pO ht'0
  -- the bare root
  have hWt' : ∀ i j,|bareRoot ν n M i j| ≤ Q2*Real.exp (-t'*torusSteps i j) := by
    intro i j
    refine (hUs i j).trans (mul_le_mul (by rw [hQ2d]; exact le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le hQ2)
    have : (0:ℝ) ≤ torusSteps i j := Nat.cast_nonneg _
    nlinarith only [this,ht's]
  have hW2 : ∀ i j,|(bareRoot ν n M*bareRoot ν n M) i j| ≤ Q2*Real.exp (-t'*torusSteps i j) := by
    intro i j
    refine (sq_decay _ hQ hs0 hUs i j).trans (mul_le_mul (by rw [hQ2d]; exact le_max_right _ _)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hQ2)
    have : (0:ℝ) ≤ torusSteps i j := Nat.cast_nonneg _
    nlinarith only [this,ht's2]
  have zb := zero_bare hν (by omega : 2*R<n+1) hC0 ht'0 ht's hQ hQ2 gE gO (gw_pt pE) (gw_pt pO) hUs hWt' hW2 PE PE' PO PO' y
  dsimp only at zb
  rw [← hmd] at zb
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
  have hUn : ‖hartreeEnergyRoot n M hν zero_le_one hε hs‖ ≤ N1 :=
    (sym_root_norm hU hK hKn).trans (by rw [hN1d]; linarith only [haU])
  have hWn : ‖bareRoot ν n M‖ ≤ N1 := by
    have := rc_norm haU (by rw [haUd]; exact rc_decay _ hQ ht hUt)
    exact this.trans (by rw [hN1d]; linarith only [hAK])
  have hEn : ‖midK n (fun y => 1*clampF g y) fE‖ ≤ N0 := rc_norm hN0 ⟨sE.1,sE.2⟩
  have hOn : ‖midK n (fun y => 1*clampF h y) fO‖ ≤ N0 := rc_norm hN0 ⟨sO.1,sO.2⟩
  have zs := zero_swap hU (bare_root_symm hν) hsf hLf.le (hroot_diff_norm hν hε hs) (hX n M) hQ ht'0 ht's htf hUs
    (midK n (fun y => 1*clampF g y) fE) (midK n (fun y => 1*clampF h y) fO) hN0 hN1 hEn hOn hUn hWn
    (Real.sqrt_pos.mpr hδ) y
  rw [← hmd,Real.sq_sqrt hδ.le] at zs
  rw [wsum_eW] at zb zs
  have hkq : C/n*(Q2*(2*(1+1/(t'/2)))^3)*max (A*(Real.exp (t'/2*R)*A)) 1=C/n*q := by rw [hqd]; ring
  rw [hkq] at zb
  have wd := wsum_depth_face (n:=n) (M:=M) (σ:=t'/2) (t:=t') le_rfl y
  have p1 := wsum_nonneg' (fun _ => zero_le_one) y
  have pd := wsum_nonneg' (fun l => (Real.exp_pos (-(t'/2)*depthR l)).le) y
  have hsplit := abs_sub_le (bil (realMat (hartreeEnergyRoot n M hν zero_le_one hε hs)
    (midK n (fun y => 1*clampF g y) fE) (midK n (fun y => 1*clampF h y) fO)) y y)
    (bil (realMat (bareRoot ν n M) (midK n (fun y => 1*clampF g y) fE) (midK n (fun y => 1*clampF h y) fO)) y y)
    (bil ((1/2:ℝ) • (posJ (fun y => 1*clampF g y)*polMat (fun β : SlabGrid n M × Bool =>
        (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)+
      polMat (fun β : SlabGrid n M × Bool => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)*
        posJ (fun y => 1*clampF g y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF h y)*polMat (fun β : SlabGrid n M × Bool =>
        -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1))+
      polMat (fun β : SlabGrid n M × Bool =>
        -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1))*
        posJ (fun y => 1*clampF h y))) y y)
  refine hsplit.trans ?_
  generalize wsum (fun _ => (1:ℝ)) y = W1 at *
  generalize wsum (fun l => Real.exp (-(t'/2)*depthR l)) y = Wd at *
  generalize wsum (faceWt (t'/2)) y = WF at *
  obtain ⟨S,hSd⟩ : ∃ x : ℝ,x=1/n+ε+δ := ⟨_,rfl⟩
  rw [← hSd]
  have i1 : 0 ≤ 1/(n:ℝ) := by positivity
  have hS1 : 1/(n:ℝ) ≤ S := by rw [hSd]; linarith only [hε,hδ]
  have hS2 : ε ≤ S := by rw [hSd]; linarith only [i1,hδ]
  have hS3 : δ ≤ S := by rw [hSd]; linarith only [i1,hε]
  have hS0 : 0 ≤ S := by linarith only [hS2,hε]
  have sm : ∀ {c x : ℝ},0 ≤ c → x ≤ S → c*x*W1 ≤ c*S*W1 := fun hc hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc) p1
  have c1 : 0 ≤ 3*(3*(1/ν^2)/(2*ν))*(1+N1^2+(N0*(N1+1))^2) := by positivity
  have c2 : 0 ≤ 3*(Lf*faceC sf*(N0*(N1+1))^2) := by positivity
  have c3 : 0 ≤ 2*(m^2*(C*R*A/2)+m*(C*q*(2/t'))) := by positivity
  have a1 : 3*(rootShiftC ν ε*(1+N1^2+(N0*(N1+1))^2)+Lf*faceC sf*δ*(N0*(N1+1))^2)*W1 ≤
      3*(3*(1/ν^2)/(2*ν))*(1+N1^2+(N0*(N1+1))^2)*S*W1+3*(Lf*faceC sf*(N0*(N1+1))^2)*S*W1 := by
    have e : 3*(rootShiftC ν ε*(1+N1^2+(N0*(N1+1))^2)+Lf*faceC sf*δ*(N0*(N1+1))^2)*W1=
        3*(3*(1/ν^2)/(2*ν))*(1+N1^2+(N0*(N1+1))^2)*ε*W1+3*(Lf*faceC sf*(N0*(N1+1))^2)*δ*W1 := by
      rw [rootShiftC]; ring
    rw [e]; linarith only [sm c1 hS2,sm c2 hS3]
  have a3 : 2*((m^2*(C*R/(2*n)*A)+m*(C/n*q*(2/t')))*W1) ≤ 2*(m^2*(C*R*A/2)+m*(C*q*(2/t')))*S*W1 := by
    have e : 2*((m^2*(C*R/(2*n)*A)+m*(C/n*q*(2/t')))*W1)=2*(m^2*(C*R*A/2)+m*(C*q*(2/t')))*(1/n)*W1 := by
      field_simp
    rw [e]; exact sm c3 hS1
  have f1 : 3*(Lf*faceC sf*δ⁻¹*m)*(0*W1+1*Wd) ≤ 3*(Lf*faceC sf*m)*(1/δ)*WF := by
    have e : 3*(Lf*faceC sf*δ⁻¹*m)*(0*W1+1*Wd)=3*(Lf*faceC sf*m)*(1/δ)*Wd := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left wd (by positivity)
  have f2 : 2*((m^2*(C*A*Real.exp (t'*R))+m*(C/n*q*(n+1)))*Wd) ≤
      2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q)))*WF := by
    have hb : C/n*q*(n+1) ≤ 2*(C*q) := by
      have : (1/(n:ℝ))*(n+1) ≤ 2 := by
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn0]; linarith only [hn1]
      have e : C/n*q*(n+1)=(1/(n:ℝ))*(n+1)*(C*q) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)
    have hb' : m^2*(C*A*Real.exp (t'*R))+m*(C/n*q*(n+1)) ≤ m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q)) := by
      have := mul_le_mul_of_nonneg_left hb (by linarith only [hm] : (0:ℝ) ≤ m)
      linarith only [this]
    have h0 : 0 ≤ m^2*(C*A*Real.exp (t'*R))+m*(C/n*q*(n+1)) := by positivity
    have := mul_le_mul hb' wd pd (by positivity)
    linarith only [this]
  have fK : 3*(Lf*faceC sf*m)*(1/δ)*WF+2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q)))*WF ≤ Kf*(1+1/δ)*WF := by
    have pF : 0 ≤ WF := le_trans pd wd
    have hi : 0 ≤ 1/δ := by positivity
    have e : Kf*(1+1/δ)*WF=(3*(Lf*faceC sf*m))*(1/δ)*WF+(2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q))))*WF+
        ((3*(Lf*faceC sf*m))*WF+(2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q))))*(1/δ)*WF) := by rw [hKfd]; ring
    have q1 : 0 ≤ (3*(Lf*faceC sf*m))*WF := by positivity
    have q2 : 0 ≤ (2*(m^2*(C*A*Real.exp (t'*R))+2*(m*(C*q))))*(1/δ)*WF := by positivity
    linarith only [e,q1,q2]
  have hK0e : K0*S*W1=3*(3*(1/ν^2)/(2*ν))*(1+N1^2+(N0*(N1+1))^2)*S*W1+3*(Lf*faceC sf*(N0*(N1+1))^2)*S*W1+
      2*(m^2*(C*R*A/2)+m*(C*q*(2/t')))*S*W1 := by rw [hK0d]; ring
  have zb' : 2*((m^2*(C*R/(2*n)*A)+m*(C/n*q*(2/t')))*W1+(m^2*(C*A*Real.exp (t'*R))+m*(C/n*q*(n+1)))*Wd)=
      2*((m^2*(C*R/(2*n)*A)+m*(C/n*q*(2/t')))*W1)+2*((m^2*(C*A*Real.exp (t'*R))+m*(C/n*q*(n+1)))*Wd) := by ring
  linarith only [zs,zb,zb',a1,a3,f1,f2,fK,hK0e]

end
end SlabHeat3D
