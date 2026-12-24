import SlabHeat3D.M4DirTerm

/-!
# M4: the one-leg transport for one term of a symbol, on the actual slab

directional.tex, le:dir-transport, one leg and one term `c(t,x)Ω^2E(k)+d(t,x)ΩO(k)` of the symbol, at
the Hartree root `U` of the self-consistent slab. All hypotheses of `transport_leg_mat` are discharged
from the data: the position factors and their first two `x`-derivatives bounded by `C` on `[-1,2]`,
point kernels of mass `A` and normal range `R`. The fourteen error forms are collected into five kinds,
with constants independent of the slab, of `ε≤e_0`, of the precision `δ` and of the vector:
the face band (`n K_b`, paid by le:dir-boundary), the potential tail (`nεK_t`, paid by le:dir-face),
the small terms `K_0(1/n+ε+δ+ε^2/δ)`, and a face weight `K_f(1+1/δ)e^{-σd}`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem hartreeM_symm (ν g ε : ℝ) (v : Field n M) : (hartreeMatrix ν g ε v)ᵀ=hartreeMatrix ν g ε v := by
  simp [hartreeMatrix,transpose_add,transpose_smul,transpose_mul]

theorem hartree_col (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) (u : I) :
    ∑ l,(abs (hartreeMatrix ν g ε v l u)) ≤ (abs (ν^2+3*ε*v u))+12*g := by
  have h := hartree_row ν g ε hg v u
  have e : ∑ l,(abs (hartreeMatrix ν g ε v l u))=∑ l,(abs (hartreeMatrix ν g ε v u l)) := by
    refine sum_congr rfl fun l _ => ?_
    rw [← transpose_apply (hartreeMatrix ν g ε v) l u,hartreeM_symm]
  rw [e]; exact h

set_option maxHeartbeats 4000000 in
/-- **The one-leg transport for one term of a symbol** (le:dir-transport, one leg, at the Hartree root). -/
theorem transport_term {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (C A : ℝ) (R : ℕ) :
    ∃ α σ Kb Kt K0 Kf : ℝ,0<α ∧ 0<σ ∧ 0 ≤ Kb ∧ 0 ≤ Kt ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧
    ∀ {δ : ℝ},0<δ → ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {g g1 g2 h h1 h2 : ℝ → ℝ},(∀ x,HasDerivAt g (g1 x) x) → (∀ x,HasDerivAt g1 (g2 x) x) →
      (∀ x,HasDerivAt h (h1 x) x) → (∀ x,HasDerivAt h1 (h2 x) x) →
      (∀ x ∈ Icc (-1:ℝ) 2,|g x| ≤ C ∧ |g1 x| ≤ C ∧ |g2 x| ≤ C ∧ |h x| ≤ C ∧ |h1 x| ≤ C ∧ |h2 x| ≤ C) →
    ∀ {fE fO : ℤ → Face M → ℝ},PtSum A R fE → PtSum A R fO → (∀ p x,fE (-p) (-x)=fE p x) →
      (∀ p x,fO (-p) (-x)=-fO p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let E := midK n g fE
    let O := midK n h fO
    let mE := midK n (fun y => 1*clampF g1 y) (ndiff fE)
    let mO := midK n (fun y => 1*clampF h1 y) (ndiff fO)
    let Am := Dm (n:=n) (M:=M) ν*physM mE mO*Dm ν
    let H : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := (1/4:ℝ) • ((Am*rotS-rotS*Am)*Wm ν)
    let Bg := (energyDriftMatrix U)ᵀ
    let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
    let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1))
    let RD := (1/2:ℝ) • (posJ (fun y => 1*clampF g1 y)*polMat σE+polMat σE*posJ (fun y => 1*clampF g1 y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF h1 y)*polMat σO+polMat σO*posJ (fun y => 1*clampF h1 y))
    let X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
      (n:ℝ) • (Bgᵀ*realMat U E O+realMat U E O*Bg)+(Bgᵀ*H+H*Bg)
    ∀ y : SlabCoord (Site n M) → ℝ,bil X y y ≤ bil RD y y+(n:ℝ)*Kb*wsum (bandW (R+1)) (dmv U y)+
      (n:ℝ)*ε*Kt*wsum (endWeight α) (dmv U y)+
      K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv U y))+
      Kf*(1+1/δ)*wsum (faceWt σ) y := by
  by_cases hAC : 0 ≤ A ∧ 0 ≤ C
  swap
  · refine ⟨1,1,0,0,0,0,one_pos,one_pos,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    intro δ hδ n M _ ε hε hs he hR g g1 g2 h h1 h2 dg dg1 dh dh1 hC fE fO pE pO hsE hsO
    exfalso; exact hAC ⟨ptsum_mass pE,(abs_nonneg _).trans (hC 0 (by norm_num)).1⟩
  obtain ⟨hA0,hC0⟩ := hAC
  obtain ⟨t,s,Q,Qi,AU,K1,KF,ht,hts,hQ,hQi,h11,h1F,hb⟩ := bare_consts hν
  obtain ⟨sf,hsf,Lf,hLf,hX⟩ := face_root_exp hν
  obtain ⟨α,hα,Cb,hCb,hpot⟩ := physical_hartree_boundary_layer hν zero_le_one he0
  have hs0 : 0<s := lt_of_lt_of_le ht hts
  have hAU : 0 ≤ AU := by
    have h := (hb 0 1 0).2.2.2.1 (Classical.arbitrary _)
    exact (sum_nonneg fun _ _ => abs_nonneg _).trans h
  have hK1 : 0 ≤ K1 := by
    have h := (hb 0 1 0).2.2.2.2.1 (Classical.arbitrary _)
    have : 0 ≤ K1*1 := (sum_nonneg fun l _ => mul_nonneg zero_le_one (abs_nonneg _)).trans h
    linarith only [this]
  have hKF : 0 ≤ KF := by
    obtain ⟨u⟩ : Nonempty (Site 0 1) := inferInstance
    have h := (hb 0 1 0).2.2.2.2.2 u
    have h0 : 0<rhoF t (0+1) u := by unfold rhoF; positivity
    have : 0 ≤ KF*rhoF t (0+1) u := (sum_nonneg fun l _ => mul_nonneg (by unfold rhoF; positivity) (abs_nonneg _)).trans h
    exact nonneg_of_mul_nonneg_left this h0
  -- the constants (independent of the slab)
  obtain ⟨AK,hAKd⟩ : ∃ x : ℝ,x=ν^2+3*e0*(1/ν^2)+12 := ⟨_,rfl⟩
  obtain ⟨F,hFd⟩ : ∃ x : ℝ,x=C*A := ⟨_,rfl⟩
  obtain ⟨F',hF'd⟩ : ∃ x : ℝ,x=C*(2*A) := ⟨_,rfl⟩
  obtain ⟨Af,hAfd⟩ : ∃ x : ℝ,x=max AK 1*F := ⟨_,rfl⟩
  obtain ⟨AP,hAPd⟩ : ∃ x : ℝ,x=max (2*A) 1 := ⟨_,rfl⟩
  obtain ⟨KP,hKPd⟩ : ∃ x : ℝ,x=Real.exp (t/2*((R+1:ℕ):ℝ))*AP := ⟨_,rfl⟩
  obtain ⟨AM,hAMd⟩ : ∃ x : ℝ,x=max F' 1 := ⟨_,rfl⟩
  obtain ⟨KρM,hKρMd⟩ : ∃ x : ℝ,x=Real.exp (sf*((R+1:ℕ):ℝ))*AM := ⟨_,rfl⟩
  obtain ⟨aq,haqd⟩ : ∃ x : ℝ,x=Qi*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  obtain ⟨uq,huqd⟩ : ∃ x : ℝ,x=Q*(2*(1+1/(s/2)))^3*(Q*(2*(1+1/(s-t/2)))^3) := ⟨_,rfl⟩
  obtain ⟨aU,haUd⟩ : ∃ x : ℝ,x=Q*(2*(1+1/(t/2)))^3 := ⟨_,rfl⟩
  obtain ⟨KH,hKHd⟩ : ∃ x : ℝ,x=(1/2)*((2*(aU+1))*(2*(4*F'))*(2*(aU+1)))*4*(2*(2*aq)) := ⟨_,rfl⟩
  obtain ⟨Kb,hKbd⟩ : ∃ x : ℝ,x=6*Af+(3/2)*(2*(AK*F)+6*e0*(1/ν^2)*F+F') := ⟨_,rfl⟩
  obtain ⟨Kt,hKtd⟩ : ∃ x : ℝ,x=3*((1+Real.exp (α*R))/2*(Cb*F)) := ⟨_,rfl⟩
  obtain ⟨k4,hk4⟩ : ∃ x : ℝ,x=(3/2)*(C*A) := ⟨_,rfl⟩
  obtain ⟨k6,hk6⟩ : ∃ x : ℝ,x=(3*(1/ν^2)/(2*ν))*(AM*AM)/2 := ⟨_,rfl⟩
  obtain ⟨k8,hk8⟩ : ∃ x : ℝ,x=(3/2)*(C*((R+1:ℕ):ℝ)*A*(AU*K1)) := ⟨_,rfl⟩
  obtain ⟨k10,hk10⟩ : ∃ x : ℝ,x=(1/4)*(C*(Q*(2*(1+1/(t/2)))^3))*(AP*KP) := ⟨_,rfl⟩
  obtain ⟨k11,hk11⟩ : ∃ x : ℝ,x=C/2*((2*(2*A))*aq)*((uq+1)*(uq+1)) := ⟨_,rfl⟩
  obtain ⟨K0,hK0d⟩ : ∃ x : ℝ,x=k4+k6+k8+k10*(2/t)+k11*(2/t)+KH+KH*(4*(3*(1/ν^2)/(2*ν))^2) := ⟨_,rfl⟩
  obtain ⟨c7,hc7⟩ : ∃ x : ℝ,x=Lf*faceC sf*(AM*KρM)/2 := ⟨_,rfl⟩
  obtain ⟨c9,hc9⟩ : ∃ x : ℝ,x=(3/2)*(C*(2*A)*(AU*KF)) := ⟨_,rfl⟩
  obtain ⟨c12,hc12⟩ : ∃ x : ℝ,x=C*((2*(2*A))*aq)*(2*((uq+1)*(uq+1))) := ⟨_,rfl⟩
  obtain ⟨Kf,hKfd⟩ : ∃ x : ℝ,x=c7+(c9+c12)*Real.exp (t*((R+1:ℕ):ℝ))+2*k10+2*k11*Real.exp (t/2*((R+1:ℕ):ℝ))+
    KH*(4*(Lf*faceC sf)^2+8) := ⟨_,rfl⟩
  -- signs
  have hAK : 0 ≤ AK := by rw [hAKd]; positivity
  have hF : 0 ≤ F := by rw [hFd]; positivity
  have hF' : 0 ≤ F' := by rw [hF'd]; positivity
  have hAf : 0 ≤ Af := by rw [hAfd]; exact mul_nonneg (le_max_of_le_right zero_le_one) hF
  have hAP1 : 1 ≤ AP := by rw [hAPd]; exact le_max_right _ _
  have hKP0 : 0 ≤ KP := by rw [hKPd]; positivity
  have hAM1 : 1 ≤ AM := by rw [hAMd]; exact le_max_right _ _
  have hKρM0 : 0 ≤ KρM := by rw [hKρMd]; positivity
  have haq : 0 ≤ aq := by rw [haqd]; positivity
  have huq : 0 ≤ uq := by
    rw [huqd]; have : 0<s-t/2 := by linarith only [ht,hts]
    positivity
  have haU : 0 ≤ aU := by rw [haUd]; positivity
  have hKH : 0 ≤ KH := by rw [hKHd]; positivity
  have hKb : 0 ≤ Kb := by rw [hKbd]; positivity
  have hKt : 0 ≤ Kt := by rw [hKtd]; positivity
  have hk4' : 0 ≤ k4 := by rw [hk4]; positivity
  have hk6' : 0 ≤ k6 := by rw [hk6]; positivity
  have hk8' : 0 ≤ k8 := by rw [hk8]; positivity
  have hk10' : 0 ≤ k10 := by rw [hk10]; positivity
  have hk11' : 0 ≤ k11 := by rw [hk11]; positivity
  have hK0 : 0 ≤ K0 := by rw [hK0d]; positivity
  have hc7' : 0 ≤ c7 := by rw [hc7]; have := faceC_pos hsf; positivity
  have hc9' : 0 ≤ c9 := by rw [hc9]; positivity
  have hc12' : 0 ≤ c12 := by rw [hc12]; positivity
  have hKf : 0 ≤ Kf := by rw [hKfd]; have := faceC_pos hsf; positivity
  refine ⟨α,min sf (t/2),Kb,Kt,K0,Kf,hα,lt_min hsf (by linarith only [ht]),hKb,hKt,hK0,hKf,?_⟩
  intro δ hδ n M _ ε hε hs heε hR g g1 g2 h h1 h2 dg dg1 dh dh1 hC fE fO pE pO hsE hsO
  dsimp only
  intro y
  obtain ⟨hUt,hUs,hi,hAUr,hK1r,hKFr⟩ := hb n M R
  have hn1 : (1:ℝ) ≤ n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  set v := hartreeProfile n M hν zero_le_one hε hs with hvd
  have hU : (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ=hartreeEnergyRoot n M hν zero_le_one hε hs :=
    root_symm hν zero_le_one hε hs
  have hK : hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs=
      hartreeMatrix ν 1 ε v := physical_energy_root_square hν zero_le_one hε hs
  have hvb : ∀ l,0<v l ∧ v l ≤ 1/ν^2 := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hvV : ∀ l,|v l| ≤ 1/ν^2 := fun l => by rw [abs_of_pos (hvb l).1]; exact (hvb l).2
  -- kernels
  have pE' := ptsum_ndiff pE
  have pO' := ptsum_ndiff pO
  have hfE := ptsum_range pE
  have hfO := ptsum_range pO
  have gE := gm_clampF (n:=n) dg1 (fun x hx => ⟨(hC x hx).2.1,(hC x hx).2.2.1⟩) pE'
  have gO := gm_clampF (n:=n) dh1 (fun x hx => ⟨(hC x hx).2.2.2.2.1,(hC x hx).2.2.2.2.2⟩) pO'
  have wE := gw_pt (n:=n) pE'
  have wO := gw_pt (n:=n) pO'
  have g0E := gm_clampF (n:=n) dg (fun x hx => ⟨(hC x hx).1,(hC x hx).2.1⟩) pE
  have g0O := gm_clampF (n:=n) dh (fun x hx => ⟨(hC x hx).2.2.2.1,(hC x hx).2.2.2.2.1⟩) pO
  have mem : ∀ x ∈ Icc (0:ℝ) 1,x ∈ Icc (-1:ℝ) 2 := fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have eE : midK n g fE=midK n (fun y => 1*clampF g y) fE :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq g (mem x hx)]) fE
  have eO : midK n h fO=midK n (fun y => 1*clampF h y) fO :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq h (mem x hx)]) fO
  have sE := midK_sums g0E
  have sO := midK_sums g0O
  rw [← eE,← hFd] at sE
  rw [← eO,← hFd] at sO
  have sME := midK_sums gE
  have sMO := midK_sums gO
  rw [← hF'd] at sME sMO
  -- the Hartree matrix
  have hKb' : ∀ l,(abs (ν^2+3*ε*v l))+12*1 ≤ AK := by
    intro l
    rw [abs_of_pos (by have := (hvb l).1; positivity),hAKd]
    have : 3*ε*v l ≤ 3*e0*(1/ν^2) := by
      have := (hvb l).2; have := (hvb l).1
      exact mul_le_mul (by linarith only [heε]) (hvb l).2 (le_of_lt (hvb l).1) (by linarith only [he00])
    linarith only [this]
  have hKr : ∀ l,∑ u,(abs (hartreeMatrix ν 1 ε v l u)) ≤ AK := fun l =>
    (hartree_row ν 1 ε zero_le_one v l).trans (hKb' l)
  have hKc : ∀ u,∑ l,(abs (hartreeMatrix ν 1 ε v l u)) ≤ AK := fun u =>
    (hartree_col ν 1 ε zero_le_one v u).trans (hKb' u)
  -- the first-order remainder
  obtain ⟨hrE,hcE'⟩ := firstDif_row ν 1 ε v g (clampF g1) fE hKr hKc sE.1 sE.2 hvV sME.1 sME.2
  obtain ⟨hrO,hcO'⟩ := firstDif_row ν 1 ε v h (clampF h1) fO hKr hKc sO.1 sO.2 hvV sMO.1 sMO.2
  -- derivatives
  have hcE : ∀ x ∈ Icc (0:ℝ) 1,HasDerivAt g (clampF g1 x) x := fun x hx => by
    rw [clampF_eq g1 (mem x hx)]; exact dg x
  have hcO : ∀ x ∈ Icc (0:ℝ) 1,HasDerivAt h (clampF h1 x) x := fun x hx => by
    rw [clampF_eq h1 (mem x hx)]; exact dh x
  have ioo : ∀ x ∈ Icc (0:ℝ) 1,x ∈ Ioo (-1:ℝ) 2 := fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hcE1 : ∀ x ∈ Icc (0:ℝ) 1,HasDerivAt (clampF g1) (g2 x) x := fun x hx => clampF_deriv (dg1 x) (ioo x hx)
  have hcO1 : ∀ x ∈ Icc (0:ℝ) 1,HasDerivAt (clampF h1) (h2 x) x := fun x hx => clampF_deriv (dh1 x) (ioo x hx)
  have hBE : ∀ x ∈ Icc (0:ℝ) 1,|g2 x| ≤ C := fun x hx => (hC x (mem x hx)).2.2.1
  have hBO : ∀ x ∈ Icc (0:ℝ) 1,|h2 x| ≤ C := fun x hx => (hC x (mem x hx)).2.2.2.2.2
  -- the periodic kernel of the first-order term
  have hAP : ∀ l,∑ u,(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ AP := fun l =>
    ((perK_rows wE).1 l).trans (by rw [hAPd]; exact le_max_left _ _)
  have hg' : ∀ d : Site n M,((R+1:ℕ):ℤ)<(abs (crep d.1)) → wrapP (ndiff fE) d=0 := fun d hd =>
    ptsum_range pE' (crep d.1) d.2 hd
  have hKP : ∀ u,∑ l,rho0 t l*(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ KP*rho0 t u := fun u => by
    have := rho0_perK (A:=AP) ht (wrapP (ndiff fE)) hg'
      (fun u => ((perK_rows wE).2 u).trans (by rw [hAPd]; exact le_max_left _ _)) u
    rw [hKPd]; exact this
  have h1P : 1 ≤ AP*KP := by
    rw [hKPd]; have := Real.one_le_exp (by positivity : (0:ℝ) ≤ t/2*((R+1:ℕ):ℝ))
    exact one_le_mul_of_one_le_of_one_le hAP1 (one_le_mul_of_one_le_of_one_le this hAP1)
  -- the midpoint kernel of the first-order term
  have hF'AM : F' ≤ AM := by rw [hAMd]; exact le_max_left _ _
  have hAM : ∀ l,∑ u,(abs (midK n (fun y => 1*clampF g1 y) (ndiff fE) l u)) ≤ AM := fun l =>
    (sME.1 l).trans hF'AM
  have hK1M : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (midK n (fun y => 1*clampF g1 y) (ndiff fE) l u)) ≤
      AM*(fun _ => (1:ℝ)) u := fun u => by
    rw [mul_one]; refine le_trans (le_of_eq (sum_congr rfl fun l _ => one_mul _)) ((sME.2 u).trans hF'AM)
  have hKρM : ∀ u,∑ l,Real.exp (-sf*faceDepth l)*(abs (midK n (fun y => 1*clampF g1 y) (ndiff fE) l u)) ≤
      KρM*Real.exp (-sf*faceDepth u) := fun u => by
    have := midK_face (n:=n) (ptsum_range pE') gE.2.1 gE.2.2.2.2 hsf.le u
    refine this.trans ?_
    rw [hKρMd,← hF'd]
    have : F' ≤ AM := hF'AM
    have e1 := Real.exp_pos (sf*((R+1:ℕ):ℝ)); have e2 := Real.exp_pos (-sf*(faceDepth u:ℝ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this e1.le) e2.le
  have h1M : 1 ≤ AM*AM := one_le_mul_of_one_le_of_one_le hAM1 hAM1
  have h2M : 1 ≤ AM*KρM := by
    rw [hKρMd]; have := Real.one_le_exp (by positivity : (0:ℝ) ≤ sf*((R+1:ℕ):ℝ))
    exact one_le_mul_of_one_le_of_one_le hAM1 (one_le_mul_of_one_le_of_one_le this hAM1)
  -- the potential tail
  have hv : ∀ l,|3*ε*(v l-periodicHartreeValue hν zero_le_one hε n M (lt_of_le_of_lt (by linarith) he0))| ≤
      (Cb*ε)*endWeight α l := fun l => hpot n M ε hε heε l
  have hqE : ∀ l l',midK n g fE l l' ≠ 0 → endWeight α l ≤ Real.exp (α*R)*endWeight α l' ∧
      endWeight α l' ≤ Real.exp (α*R)*endWeight α l := fun l l' hl => midK_weight hfE g hα.le l l' hl
  have hqO : ∀ l l',midK n h fO l l' ≠ 0 → endWeight α l ≤ Real.exp (α*R)*endWeight α l' ∧
      endWeight α l' ≤ Real.exp (α*R)*endWeight α l := fun l l' hl => midK_weight hfO h hα.le l l' hl
  -- the friction
  have fr := fric_rows (hartreeMatrix ν 1 ε v) (midK n g fE) hKr hKc sE.1 sE.2
  have hAKF : AK*F ≤ Af := by rw [hAfd]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hF
  have hFAf : F ≤ Af := by rw [hAfd]; nlinarith only [le_max_right AK 1,hF]
  have hrP : ∀ l,∑ l',(abs (((1/2:ℝ) • (hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs*
      midK n g fE+midK n g fE*(hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs))) l l')) ≤ Af :=
    fun l => by rw [hK]; exact (fr.1 l).trans hAKF
  have hcP : ∀ l',∑ l,(abs (((1/2:ℝ) • (hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs*
      midK n g fE+midK n g fE*(hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs))) l l')) ≤ Af :=
    fun l' => by rw [hK]; exact (fr.2 l').trans hAKF
  have key := transport_leg_mat (n:=n) (M:=M) hν v hU hK hR hfE hfO hsE hsO hcE hcE1 hBE hcO hcO1 hBO gE gO wE wO
    hrE hcE' hrO hcO' ht hts hQ hQi hUt hUs hi hAUr hK1r hKFr h11 h1F hAP hKP h1P hsf hLf.le
    (hroot_diff_norm hν hε hs) (hX n M) hAM hK1M hKρM h1M h2M _ (endWeight α) (fun l => (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le hv hqE sE.1 sE.2 hqO sO.1 sO.2 hrP hcP
    (fun l => (sO.1 l).trans hFAf) (fun l' => (sO.2 l').trans hFAf) hδ
  dsimp only at key
  refine (key y).trans ?_
  -- the norm of the off-diagonal correction
  have hH := hcorr_norm (rc_decay _ hQ ht hUt) (rc_decay _ hQi ht hi) ⟨sME.1,sME.2⟩ ⟨sMO.1,sMO.2⟩
  dsimp only at hH
  rw [← haUd,← haqd,← hKHd] at hH
  have hσt : min sf (t/2) ≤ t/2 := min_le_right _ _
  have hσs : min sf (t/2) ≤ sf := min_le_left _ _
  have wF := wsum_rhoF (n:=n) (M:=M) hσt (R+1) y
  have w0 := wsum_rho0 (n:=n) (M:=M) hσt y
  have wR := wsum_rhoR (n:=n) (M:=M) hσt (R+1) y
  have wX := wsum_expf (n:=n) (M:=M) hσs y
  have p1 := wsum_nonneg' (fun _ => zero_le_one) y
  have p1d := wsum_nonneg' (fun _ => zero_le_one) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)
  have pB := wsum_nonneg' (fun l => bandW_nonneg (R+1) l) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)
  have pF := wsum_nonneg' (fun l => faceWt_nonneg (min sf (t/2)) l) y
  have pX := wsum_nonneg' (fun l => (Real.exp_pos (-sf*faceDepth l)).le) y
  simp only [bil_add,bil_smul_wdiag,bil_smul_dWE]
  rw [← haqd,← huqd]
  set Hn := ‖(1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF g1 y) (ndiff fE))
    (midK n (fun y => 1*clampF h1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF g1 y)
    (ndiff fE)) (midK n (fun y => 1*clampF h1 y) (ndiff fO))*Dm ν))*Wm ν)‖ with hHn
  have hHn0 : 0 ≤ Hn := norm_nonneg _
  generalize wsum (fun _ => (1:ℝ)) y = W1 at *
  generalize wsum (fun _ => (1:ℝ)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y) = W1d at *
  generalize wsum (bandW (R+1)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y) = WB at *
  generalize wsum (endWeight α) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y) = WE at *
  generalize wsum (faceWt (min sf (t/2))) y = WF at *
  generalize wsum (fun x => Real.exp (-sf*faceDepth x)) y = WX at *
  generalize wsum (rhoF t (R+1)) y = WrF at *
  generalize wsum (rho0 t) y = Wr0 at *
  generalize wsum (rhoR t (R+1)) y = WrR at *
  -- the parameters
  have hn0 : (0:ℝ)<n := by linarith only [hn1]
  have hεa : |ε|=ε := abs_of_nonneg hε
  rw [hεa]
  obtain ⟨S,hSd⟩ : ∃ x : ℝ,x=1/n+ε+δ+ε^2/δ := ⟨_,rfl⟩
  rw [← hSd]
  have i1 : 0 ≤ 1/(n:ℝ) := by positivity
  have i2 : 0 ≤ ε^2/δ := by positivity
  have hS1 : 1/(n:ℝ) ≤ S := by rw [hSd]; linarith only [i2,hε,hδ]
  have hS2 : ε ≤ S := by rw [hSd]; linarith only [i1,i2,hδ]
  have hS3 : δ ≤ S := by rw [hSd]; linarith only [i1,i2,hε]
  have hS4 : ε^2/δ ≤ S := by rw [hSd]; linarith only [i1,hε,hδ]
  have hS0 : 0 ≤ S := by linarith only [hS2,hε]
  have sm : ∀ {c x W : ℝ},0 ≤ c → x ≤ S → 0 ≤ W → W ≤ W1+W1d → c*x*W ≤ c*S*(W1+W1d) := by
    intro c x W hc hx hW hW'
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx hc) hW' hW (mul_nonneg hc hS0)
  have hW1 : W1 ≤ W1+W1d := by linarith only [p1d]
  have hW1d : W1d ≤ W1+W1d := by linarith only [p1]
  have hninv : (n:ℝ)*(1/n)=1 := by field_simp
  -- the potential tail
  have t2 : 3*((1+Real.exp (α*R))/2*(n*(Cb*ε)*F))*WE=n*ε*Kt*WE := by rw [hKtd]; ring
  -- the band
  have t35 : n*(6*Af)*WB+3/2*(n*(2*(AK*F)+6*ε*(1/ν^2)*F)+F')*WB ≤ n*Kb*WB := by
    have a1 : 6*ε*(1/ν^2)*F ≤ 6*e0*(1/ν^2)*F := by
      have : 0 ≤ (1/ν^2)*F := by positivity
      nlinarith only [this,heε]
    have a2 : F' ≤ n*F' := by nlinarith only [hn1,hF']
    have : n*(6*Af)+3/2*(n*(2*(AK*F)+6*ε*(1/ν^2)*F)+F') ≤ n*Kb := by
      rw [hKbd]; nlinarith only [a1,a2,hn1]
    nlinarith only [this,pB]
  -- the small terms
  have t4 : 3/2*(1*C/(2*n)*(2*A))*W1d ≤ k4*S*(W1+W1d) := by
    have : 3/2*(1*C/(2*n)*(2*A))*W1d=k4*(1/n)*W1d := by rw [hk4]; field_simp
    rw [this]; exact sm hk4' hS1 p1d hW1d
  have t6 : rootShiftC ν ε*(AM*AM)/2*W1 ≤ k6*S*(W1+W1d) := by
    have : rootShiftC ν ε*(AM*AM)/2*W1=k6*ε*W1 := by rw [hk6,rootShiftC]; ring
    rw [this]; exact sm hk6' hS2 p1 hW1
  have t8 : 3/2*(C*((R+1:ℕ):ℝ)/(2*n)*(2*A)*(AU*K1))*W1 ≤ k8*S*(W1+W1d) := by
    have : 3/2*(C*((R+1:ℕ):ℝ)/(2*n)*(2*A)*(AU*K1))*W1=k8*(1/n)*W1 := by rw [hk8]; field_simp
    rw [this]; exact sm hk8' hS1 p1 hW1
  have hQa : Q*(2*(1+1/(t/2)))^3=aU := haUd.symm
  have t10 : 1/4*(C/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)*Wr0 ≤ k10*(2/t)*S*(W1+W1d)+2*k10*WF := by
    have e : 1/4*(C/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)=k10*(1/n) := by rw [hk10]; field_simp
    rw [e]
    have h1 : k10*(1/n)*Wr0 ≤ k10*(1/n)*(2/t*W1+(n+1)*WF) := mul_le_mul_of_nonneg_left w0 (by positivity)
    have h2 : k10*(1/n)*((n+1)*WF) ≤ 2*k10*WF := by
      have : (1/(n:ℝ))*(n+1) ≤ 2 := by
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn0]; linarith only [hn1]
      nlinarith only [this,mul_nonneg hk10' pF]
    have h3 := sm (mul_nonneg hk10' (by positivity : (0:ℝ) ≤ 2/t)) hS1 p1 hW1
    have h4 : k10*(1/n)*(2/t*W1+(n+1)*WF)=k10*(2/t)*(1/n)*W1+k10*(1/n)*((n+1)*WF) := by ring
    linarith only [h1,h2,h3,h4]
  have t11 : C/(2*n)*(2*(2*A)*aq)*((uq+1)*(uq+1))*WrR ≤
      k11*(2/t)*S*(W1+W1d)+2*k11*Real.exp (t/2*((R+1:ℕ):ℝ))*WF := by
    have e : C/(2*n)*(2*(2*A)*aq)*((uq+1)*(uq+1))=k11*(1/n) := by rw [hk11]; field_simp
    rw [e]
    have h1 : k11*(1/n)*WrR ≤ k11*(1/n)*(2/t*W1+(n+1)*Real.exp (t/2*((R+1:ℕ):ℝ))*WF) :=
      mul_le_mul_of_nonneg_left wR (by positivity)
    have h2 : k11*(1/n)*((n+1)*Real.exp (t/2*((R+1:ℕ):ℝ))*WF) ≤ 2*k11*Real.exp (t/2*((R+1:ℕ):ℝ))*WF := by
      have : (1/(n:ℝ))*(n+1) ≤ 2 := by
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn0]; linarith only [hn1]
      have := mul_le_mul_of_nonneg_right this
        (mul_nonneg (mul_nonneg hk11' (Real.exp_pos (t/2*((R+1:ℕ):ℝ))).le) pF)
      have e1 : k11*(1/n)*((n+1)*Real.exp (t/2*((R+1:ℕ):ℝ))*WF)=
        1/(n:ℝ)*(n+1)*(k11*Real.exp (t/2*((R+1:ℕ):ℝ))*WF) := by ring
      have e2 : 2*k11*Real.exp (t/2*((R+1:ℕ):ℝ))*WF=2*(k11*Real.exp (t/2*((R+1:ℕ):ℝ))*WF) := by ring
      rw [e1,e2]; exact this
    have h3 := sm (mul_nonneg hk11' (by positivity : (0:ℝ) ≤ 2/t)) hS1 p1 hW1
    have h4 : k11*(1/n)*(2/t*W1+(n+1)*Real.exp (t/2*((R+1:ℕ):ℝ))*WF)=
        k11*(2/t)*(1/n)*W1+k11*(1/n)*((n+1)*Real.exp (t/2*((R+1:ℕ):ℝ))*WF) := by ring
    linarith only [h1,h2,h3,h4]
  have t13 : (Hn*δ+Hn*(δ⁻¹*(4*rootShiftC ν ε^2)))*W1 ≤
      KH*S*(W1+W1d)+KH*(4*(3*(1/ν^2)/(2*ν))^2)*S*(W1+W1d) := by
    have e : Hn*(δ⁻¹*(4*rootShiftC ν ε^2))=Hn*(4*(3*(1/ν^2)/(2*ν))^2)*(ε^2/δ) := by
      rw [rootShiftC]; field_simp
    rw [e,add_mul]
    have h1 : Hn*δ*W1 ≤ KH*δ*W1 := by nlinarith only [hH,mul_nonneg hδ.le p1]
    have h2 := sm hKH hS3 p1 hW1
    have c0 : 0 ≤ (4*(3*(1/ν^2)/(2*ν))^2) := by positivity
    have h3 : Hn*(4*(3*(1/ν^2)/(2*ν))^2)*(ε^2/δ)*W1 ≤ KH*(4*(3*(1/ν^2)/(2*ν))^2)*(ε^2/δ)*W1 := by
      nlinarith only [hH,mul_nonneg (mul_nonneg c0 i2) p1]
    have h4 := sm (mul_nonneg hKH c0) hS4 p1 hW1
    linarith only [h1,h2,h3,h4]
  -- the face weights
  have f7 : Lf*faceC sf*(AM*KρM)/2*WX ≤ c7*WF := by rw [← hc7]; exact mul_le_mul_of_nonneg_left wX hc7'
  have f9 : 3/2*(C*(2*A)*(AU*KF))*WrF ≤ c9*Real.exp (t*((R+1:ℕ):ℝ))*WF := by
    rw [← hc9,mul_assoc]; exact mul_le_mul_of_nonneg_left wF hc9'
  have f12 : C*(2*(2*A)*aq)*(2*((uq+1)*(uq+1)))*WrF ≤ c12*Real.exp (t*((R+1:ℕ):ℝ))*WF := by
    rw [← hc12,mul_assoc]; exact mul_le_mul_of_nonneg_left wF hc12'
  have f14 : Hn*(δ⁻¹*(4*(Lf*faceC sf)^2+8))*WX ≤ KH*(4*(Lf*faceC sf)^2+8)*(1/δ)*WF := by
    have c0 : 0 ≤ 4*(Lf*faceC sf)^2+8 := by positivity
    have e : Hn*(δ⁻¹*(4*(Lf*faceC sf)^2+8))*WX=Hn*(4*(Lf*faceC sf)^2+8)*(1/δ)*WX := by ring
    rw [e]
    have hi : 0 ≤ 1/δ := by positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH c0) hi) wX pX
      (mul_nonneg (mul_nonneg hKH c0) hi)
    exact this
  have fK : (c7+(c9+c12)*Real.exp (t*((R+1:ℕ):ℝ))+2*k10+2*k11*Real.exp (t/2*((R+1:ℕ):ℝ)))*WF+
      KH*(4*(Lf*faceC sf)^2+8)*(1/δ)*WF ≤ Kf*(1+1/δ)*WF := by
    have hi : 0 ≤ 1/δ := by positivity
    have q1 : c7+(c9+c12)*Real.exp (t*((R+1:ℕ):ℝ))+2*k10+2*k11*Real.exp (t/2*((R+1:ℕ):ℝ)) ≤ Kf := by
      rw [hKfd]; have : 0 ≤ KH*(4*(Lf*faceC sf)^2+8) := by positivity
      linarith only [this]
    have q2 : KH*(4*(Lf*faceC sf)^2+8) ≤ Kf := by
      rw [hKfd]; have : 0 ≤ c7+(c9+c12)*Real.exp (t*((R+1:ℕ):ℝ))+2*k10+2*k11*Real.exp (t/2*((R+1:ℕ):ℝ)) := by
        positivity
      linarith only [this]
    have r1 := mul_le_mul_of_nonneg_right q1 pF
    have r2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q2 hi) pF
    have : Kf*(1+1/δ)*WF=Kf*WF+Kf*(1/δ)*WF := by ring
    linarith only [r1,r2,this]
  have hK0e : K0*S*(W1+W1d)=k4*S*(W1+W1d)+k6*S*(W1+W1d)+k8*S*(W1+W1d)+k10*(2/t)*S*(W1+W1d)+
      k11*(2/t)*S*(W1+W1d)+KH*S*(W1+W1d)+KH*(4*(3*(1/ν^2)/(2*ν))^2)*S*(W1+W1d) := by rw [hK0d]; ring
  linarith only [t2,t35,t4,t6,t8,t10,t11,t13,f7,f9,f12,f14,fK,hK0e]

end
end SlabHeat3D
