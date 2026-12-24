import SlabHeat3D.M4DirTensorCmp

/-!
# M4: le:dir-transport on one leg with a diagonal right side

directional.tex, le:dir-transport. The right side of `dir_transport` is reduced to four kinds of
one-leg forms: the readout `τ([v∂_xb]-[∂_tb])`, a face weight `e^{-σd}` with coefficient
`τK(nε+1+1/δ)`, the identity with the small coefficient `τK(1/n+ε+δ+ε^2/δ+nε^3)`, and `-nΓ`. The potential
tail is moved by `tail_dmv`, and `‖(Uz,p)‖≤(‖U‖+1)‖y‖`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem faceWt_mono {n M : ℕ} {σ σ' : ℝ} (h : σ' ≤ σ) (l : Site n M) : faceWt σ l ≤ faceWt σ' l := by
  unfold faceWt
  have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem wsum_mono_w {n M : ℕ} [NeZero M] {ρ ρ' : Site n M → ℝ} (h : ∀ l,ρ l ≤ ρ' l) (y : SlabCoord (Site n M) → ℝ) :
    wsum ρ y ≤ wsum ρ' y := by
  unfold wsum
  exact add_le_add (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _))
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _))

theorem wsum_one_dmv {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ) {N : ℝ} (hU : ‖U‖ ≤ N)
    (y : SlabCoord (Site n M) → ℝ) : wsum (fun _ => 1) (dmv U y) ≤ (N^2+1)*wsum (fun _ => 1) y := by
  unfold wsum
  simp only [dmv_inl,dmv_inr,one_mul]
  have h := mulVec_sq_le U (y ∘ Sum.inl)
  have h2 : ‖U‖^2 ≤ N^2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
  have a : 0 ≤ ∑ l,y (Sum.inl l)^2 := sum_nonneg fun l _ => sq_nonneg _
  have b : 0 ≤ ∑ l,y (Sum.inr l)^2 := sum_nonneg fun l _ => sq_nonneg _
  simp only [mulVec,dotProduct,Function.comp] at h
  nlinarith

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **le:dir-transport, one leg, with a diagonal right side.** -/
theorem dir_transport_y {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ σ K Cn : ℝ,0<σ ∧ 0 ≤ K ∧ 0 ≤ Cn ∧
    ∀ {δb : ℝ},0<δb → ∃ τ1 KH : ℝ,0<τ1 ∧ 0 ≤ KH ∧ ∀ {τ : ℝ},0 ≤ τ → τ ≤ τ1 → ∀ {δ : ℝ},0<δ →
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧
      (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    ∃ Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,Hbᵀ=Hb ∧
    (∀ x z : SlabCoord (Site n M) → ℝ,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) ∧
    (∀ y : SlabCoord (Site n M) → ℝ,|bil Hb y y| ≤ KH*∑ l ∈ Finset.range (2*R+5),faceMom U y l^2) ∧
    (∃ cb : ℕ → ℝ,(∀ l,|cb l| ≤ KH) ∧ Hb=∑ l ∈ Finset.range (2*R+3),cb l • faceHM B l) ∧
    let Sw := fun t => 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R+4))ᵀ*B^(2*R+4)))
    let Ss := fun t => (1/2:ℝ) • (Sw t+(Sw t)ᵀ)
    ∀ t ∈ Set.Icc 0 T0,t ≠ T1 →
    let S' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)
    let Y := τ • symRD ν T1 S c d fE fO t+(τ*K*(n*ε+1+1/δ)) • wdiag (faceWt σ)+
      (τ*K*(1/n+ε+δ+ε^2/δ+n*ε^3)) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-
      (n:ℝ) • faceGamma
    (Ss t)ᵀ=Ss t ∧ (∀ y,wsum (fun _ => 1) y/2 ≤ bil (Ss t) y y ∧ bil (Ss t) y y ≤ 3/2*wsum (fun _ => 1) y) ∧
    EDeriv Ss S' t ∧ ∀ y,bil ((n:ℝ) • (Bᵀ*Ss t+Ss t*B)-S') y y ≤ bil Y y y := by
  obtain ⟨α,σ1,Kt,K0,Kf,Cn,hα,hσ1,hKt,hK0,hKf,hCn,dt⟩ := dir_transport hν he0 he00 S T0 hc A R
  obtain ⟨σ2,hσ2,Kd,hKd,tl⟩ := tail_dmv hν hα
  obtain ⟨N1,hN1d⟩ : ∃ x : ℝ,x=ν^2+3*e0*(1/ν^2)+13 := ⟨_,rfl⟩
  have hN1 : 0 ≤ N1 := by
    rw [hN1d]; have : 0 ≤ 3*e0*(1/ν^2) := mul_nonneg (by linarith only [he00]) (by positivity)
    have := sq_nonneg ν; linarith only [this,‹0 ≤ 3*e0*(1/ν^2)›]
  obtain ⟨K,hKdef⟩ : ∃ x : ℝ,x=Kt*Kd+Kf+Kt*3*(3*(1/ν^2)/(2*ν))^2+K0*(N1^2+2) := ⟨_,rfl⟩
  have hK : 0 ≤ K := by
    rw [hKdef]; have := mul_nonneg hKt hKd
    have := mul_nonneg (mul_nonneg hKt (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg (3*(1/ν^2)/(2*ν)))
    have := mul_nonneg hK0 (by positivity : (0:ℝ) ≤ N1^2+2); linarith
  refine ⟨min σ1 σ2,K,Cn,lt_min hσ1 hσ2,hK,hCn,fun {δb} hδb => ?_⟩
  obtain ⟨τ1,KH,hτ1,hKH,dt2⟩ := dt hδb
  refine ⟨τ1,KH,hτ1,hKH,fun {τ} hτ hτ1' {δ} hδ n M _ ε hε hs heε hR fE fO hf => ?_⟩
  obtain ⟨Hb,hHb,hHo,hHf,hHs,dt3⟩ := dt2 hτ hτ1' hδ n M ε hε hs heε hR hf
  refine ⟨Hb,hHb,hHo,hHf,hHs,?_⟩
  intro Sw Ss t ht hT S' Y
  obtain ⟨h1,h2,h3,h4⟩ := dt3 t ht hT
  refine ⟨h1,h2,h3,fun y => (h4 y).trans ?_⟩
  -- the norm of the root
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs with hUd
  set v := hartreeProfile n M hν zero_le_one hε hs with hvd
  have hU : Uᵀ=U := root_symm hν zero_le_one hε hs
  have hKs : U*U=hartreeMatrix ν 1 ε v := physical_energy_root_square hν zero_le_one hε hs
  have hvb : ∀ l,0<v l ∧ v l ≤ 1/ν^2 := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hKb' : ∀ l,(abs (ν^2+3*ε*v l))+12*1 ≤ N1-1 := by
    intro l
    rw [abs_of_pos (by have := (hvb l).1; positivity),hN1d]
    have : 3*ε*v l ≤ 3*e0*(1/ν^2) :=
      mul_le_mul (by linarith only [heε]) (hvb l).2 (le_of_lt (hvb l).1) (by linarith only [he00])
    linarith only [this]
  have hN11 : 0 ≤ N1-1 := by
    have : 0 ≤ 3*e0*(1/ν^2) := mul_nonneg (by linarith only [he00]) (by positivity)
    rw [hN1d]; nlinarith [sq_nonneg ν]
  have hKn : ‖hartreeMatrix ν 1 ε v‖ ≤ N1-1 :=
    rc_norm hN11 ⟨fun l => (hartree_row ν 1 ε zero_le_one v l).trans (hKb' l),
      fun u => (hartree_col ν 1 ε zero_le_one v u).trans (hKb' u)⟩
  have hUn : ‖U‖ ≤ N1 := by have := sym_root_norm hU hKs hKn; linarith only [this]
  -- the pieces
  have t1 := tl n M hε hs y
  have t2 := wsum_one_dmv U hUn y
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have p1 := wsum_nonneg' (fun _ => zero_le_one) y
  have pf := wsum_nonneg' (faceWt_nonneg (min σ1 σ2)) y
  have m1 := wsum_mono_w (faceWt_mono (n:=n) (M:=M) (min_le_left σ1 σ2)) y
  have m2 := wsum_mono_w (faceWt_mono (n:=n) (M:=M) (min_le_right σ1 σ2)) y
  have hr : rootShiftC ν ε^2=ε^2*(3*(1/ν^2)/(2*ν))^2 := by unfold rootShiftC; ring
  rw [hr] at t1
  simp only [Y]
  simp only [bil_sub,bil_add,bil_smul,← wsum_bil,← wsum_dW]
  have w1 : bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y=wsum (fun _ => 1) y := by
    rw [wsum_bil]; congr 1; unfold wdiag
    rw [← diagonal_one]; congr 1; funext a; rcases a with a|a <;> rfl
  rw [w1]
  -- coefficients
  obtain ⟨Sd,hSdd⟩ : ∃ x : ℝ,x=1/(n:ℝ)+ε+δ+ε^2/δ := ⟨_,rfl⟩
  have hSd : 0 ≤ Sd := by rw [hSdd]; positivity
  have i1 : 0 ≤ 1/δ := by positivity
  rw [← hSdd]
  rw [← hUd] at t1
  obtain ⟨c2,hc2⟩ : ∃ x : ℝ,x=(3*(1/ν^2)/(2*ν))^2 := ⟨_,rfl⟩
  rw [← hc2] at t1 hKdef
  have hc20 : 0 ≤ c2 := by rw [hc2]; exact sq_nonneg _
  set Wf := wsum (faceWt (min σ1 σ2)) y
  set W1 := wsum (fun _ => (1:ℝ)) y
  set E := wsum (endWeight α) (dmv U y)
  have hne : 0 ≤ (n:ℝ)*ε := mul_nonneg hn0 hε
  have t1' : E ≤ Kd*Wf+3*(ε^2*c2)*W1 := t1.trans (by have := mul_le_mul_of_nonneg_left m2 hKd; linarith)
  have kA : Kt*Kd ≤ K := by
    rw [hKdef]; have := mul_nonneg (mul_nonneg hKt (by norm_num : (0:ℝ) ≤ 3)) hc20
    have := mul_nonneg hK0 (by positivity : (0:ℝ) ≤ N1^2+2); linarith
  have kB : K0*(N1^2+2) ≤ K := by
    rw [hKdef]; have := mul_nonneg (mul_nonneg hKt (by norm_num : (0:ℝ) ≤ 3)) hc20
    have := mul_nonneg hKt hKd; linarith
  have kC : Kf ≤ K := by
    rw [hKdef]; have := mul_nonneg (mul_nonneg hKt (by norm_num : (0:ℝ) ≤ 3)) hc20
    have := mul_nonneg hKt hKd; have := mul_nonneg hK0 (by positivity : (0:ℝ) ≤ N1^2+2); linarith
  have kD : Kt*3*c2 ≤ K := by
    rw [hKdef]; have := mul_nonneg hKt hKd
    have := mul_nonneg hK0 (by positivity : (0:ℝ) ≤ N1^2+2); linarith
  have pA : (n:ℝ)*ε*Kt*E ≤ (n*ε)*K*Wf+(n*ε^3)*K*W1 := by
    have a := mul_le_mul_of_nonneg_left t1' (mul_nonneg hne hKt)
    have b := mul_le_mul_of_nonneg_right kA (mul_nonneg hne pf)
    have c := mul_le_mul_of_nonneg_right kD (mul_nonneg (mul_nonneg hn0 (pow_nonneg hε 3)) p1)
    have e1 : (n:ℝ)*ε*Kt*(Kd*Wf+3*(ε^2*c2)*W1)=Kt*Kd*((n*ε)*Wf)+Kt*3*c2*((n*ε^3)*W1) := by ring
    nlinarith
  have pB : K0*Sd*(W1+wsum (fun _ => 1) (dmv U y)) ≤ K*Sd*W1 := by
    have a : W1+wsum (fun _ => 1) (dmv U y) ≤ (N1^2+2)*W1 := by linarith
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg hK0 hSd)
    have c := mul_le_mul_of_nonneg_right kB (mul_nonneg hSd p1)
    nlinarith
  have pC : Kf*(1+1/δ)*wsum (faceWt σ1) y ≤ K*(1+1/δ)*Wf := by
    have a := mul_le_mul_of_nonneg_left m1 (mul_nonneg hKf (by positivity : (0:ℝ) ≤ 1+1/δ))
    have b := mul_le_mul_of_nonneg_right kC (mul_nonneg (by positivity : (0:ℝ) ≤ 1+1/δ) pf)
    nlinarith
  have tot : bil (symRD ν T1 S c d fE fO t) y y+(n:ℝ)*ε*Kt*E+K0*Sd*(W1+wsum (fun _ => 1) (dmv U y))+
      Kf*(1+1/δ)*wsum (faceWt σ1) y ≤ bil (symRD ν T1 S c d fE fO t) y y+K*(n*ε+1+1/δ)*Wf+K*(Sd+n*ε^3)*W1 := by
    nlinarith
  have := mul_le_mul_of_nonneg_left tot hτ
  nlinarith

end
end SlabHeat3D
