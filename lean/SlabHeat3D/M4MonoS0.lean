import SlabHeat3D.M4DescTest
import SlabHeat3D.M4SrcEta
import SlabHeat3D.M4MonoAux

/-!
# M4: the remainder bounds grow with the size of the source

The test source is `S_0=nε𝖱G`. The bounds `recF`, `descTestB` and `srcEtaB` read it only through
`‖S_0‖`, as a nonnegative factor. With `‖S_0‖\le|nε|\,\mathrm{raiseCost}\,‖G‖` and `‖G‖` fixed by
the normalisation of the test (`weakAt_of_test_norm`), they are bounded by their values at that
upper bound, which do not depend on `G`. This makes the errors uniform over the tests.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
noncomputable section

theorem recF_nonneg {n : ℕ} {ν ε : ℝ} {Bc Bc' : ℕ → ℕ → ℝ} {sc : ℕ → ℝ} {b0 p Xχ S0n : ℝ}
    (hBc : ∀ i l,0 ≤ Bc i l) (hBc' : ∀ i l,0 ≤ Bc' i l) (hb0 : 0 ≤ b0) (hp : 0 ≤ p) (hXc : 0 ≤ Xχ*S0n)
    (i l : ℕ) : 0 ≤ recF n ν ε Bc Bc' sc b0 p Xχ S0n i l := by
  have hrc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  have I1 : 0 ≤ (if i=0 then (if l=0 then Xχ*S0n else 0) else
      abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l)) := by
    split_ifs
    · exact hXc
    · exact le_rfl
    · have := hrc (2*(i-1)+3); have := hBc (i-1) l; positivity
  have I2 : 0 ≤ (if l=0 then 0 else b0*(p*Bc i (l-1))) := by
    split_ifs
    · exact le_rfl
    · have := hBc i (l-1); positivity
  unfold recF
  have := hBc i l; have := hBc' i l
  have : 0 ≤ |sc i| *Bc i l := mul_nonneg (abs_nonneg _) (hBc i l)
  have : 0 ≤ (Bc' i l+|sc i| *Bc i l+(if i=0 then (if l=0 then Xχ*S0n else 0) else
      abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l))+(if l=0 then 0 else b0*(p*Bc i (l-1))))/Real.sqrt n :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem recF_mono_S0 {n : ℕ} {ν ε : ℝ} {Bc Bc' : ℕ → ℕ → ℝ} {sc : ℕ → ℝ} {b0 p Xχ S0n S0n' : ℝ}
    (hXχ : 0 ≤ Xχ) (h : S0n ≤ S0n') (i l : ℕ) :
    recF n ν ε Bc Bc' sc b0 p Xχ S0n i l ≤ recF n ν ε Bc Bc' sc b0 p Xχ S0n' i l := by
  unfold recF
  have : (if i=0 then (if l=0 then Xχ*S0n else 0) else abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l)) ≤
      (if i=0 then (if l=0 then Xχ*S0n' else 0) else abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l)) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left h hXχ
    · exact le_rfl
    · exact le_rfl
  have := div_le_div_of_nonneg_right (c := Real.sqrt n) (a := Bc' i l+|sc i| *Bc i l+
    (if i=0 then (if l=0 then Xχ*S0n else 0) else abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l))+
    (if l=0 then 0 else b0*(p*Bc i (l-1))))
    (b := Bc' i l+|sc i| *Bc i l+
    (if i=0 then (if l=0 then Xχ*S0n' else 0) else abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l))+
    (if l=0 then 0 else b0*(p*Bc i (l-1)))) (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem newErrS_mono_Cd {n i : ℕ} {b0 s r T Zs Zd Cd Cd' C0 cS : ℝ} {g0 : ℝ → ℝ} (hT : 0 ≤ T) (hZs : 0 ≤ Zs)
    (hC0 : 0 ≤ C0) (hcS : 0 ≤ cS) (hCd : 0 ≤ Cd) (h : Cd ≤ Cd') :
    newErrS n i b0 s r T Zs Zd Cd C0 g0 cS ≤ newErrS n i b0 s r T Zs Zd Cd' C0 g0 cS := by
  unfold newErrS
  have : Real.sqrt (2*Zs*(T*Cd))+T*Cd ≤ Real.sqrt (2*Zs*(T*Cd'))+T*Cd' := by gcongr
  have : 0 ≤ Real.sqrt (2*Zs*(T*Cd))+T*Cd := by positivity
  gcongr

theorem descTestB_mono_S0 (ν : ℝ) (n i l : ℕ) {ε b0 B C p Xχ Xχ' S0n S0n' Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ
    Kr0 : ℝ} (sc : ℕ → ℝ) (hε : 0 ≤ ε) (hb0 : 0 ≤ b0) (hB : 0 ≤ B) (hC : 0<C) (hp : 0 ≤ p)
    (hXχ : 0 ≤ Xχ) (hXχ' : 0 ≤ Xχ') (hGn : 0 ≤ Gn) (hσ : 0 ≤ σ) (hLk : 0 ≤ Lk) (hmc : 0 ≤ mc)
    (hKr0 : 0 ≤ Kr0) (hCs : 0 ≤ Cs) (hμs : 0<μs) (hS0 : 0 ≤ S0n) (h : S0n ≤ S0n') :
    descTestB ν n i l ε b0 B C p Xχ Xχ' S0n Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ Kr0 sc ≤
      descTestB ν n i l ε b0 B C p Xχ Xχ' S0n' Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ Kr0 sc := by
  set X := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn) with hXd
  set X' := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' Gn) with hX'd
  have hq : 0 ≤ b0*p*B := by positivity
  have hx0 : 0 ≤ x00 n ν ε C B Xχ Gn := by unfold x00; positivity
  have hx0' : 0 ≤ x00 n ν ε C B Xχ' Gn := by unfold x00; positivity
  have hX : ∀ i l,0 ≤ X i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) hq hx0
  have hX' : ∀ i l,0 ≤ X' i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) hq hx0'
  have hT : 0 ≤ Ustar n := by unfold Ustar; positivity
  have r0 : 0 ≤ recF n ν ε X X' sc b0 p Xχ S0n i l/Real.sqrt n :=
    div_nonneg (recF_nonneg hX hX' hb0 hp (mul_nonneg hXχ hS0) i l) (Real.sqrt_nonneg _)
  have r1 : recF n ν ε X X' sc b0 p Xχ S0n i l/Real.sqrt n ≤ recF n ν ε X X' sc b0 p Xχ S0n' i l/Real.sqrt n :=
    div_le_div_of_nonneg_right (recF_mono_S0 hXχ h i l) (Real.sqrt_nonneg _)
  have hC0 : 0 ≤ Lk*mc*(a0^4*σ^2) := by positivity
  have e1 := newErrS_mono_Cd (n:=n) (i:=i) (b0:=b0) (s:=sc (i+1)) (r:=B) (Zd:=X' i l) (g0:=kerG Lk mc a0 σ)
    hT (hX i l) hC0 hσ r0 r1
  have k1 : ∀ l',2^(i+l')*Kr0^i*(b0*p*B)^l'*(Xχ*S0n) ≤ 2^(i+l')*Kr0^i*(b0*p*B)^l'*(Xχ*S0n') := fun l' => by
    have : 0 ≤ 2^(i+l')*Kr0^i*(b0*p*B)^l' := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hXχ) this
  have hw : 0 ≤ wS σ Cs μs (2*i+3) := by unfold wS; have := le_max_left 1 σ; positivity
  simp only [descTestB]
  rw [← hXd,← hX'd]
  have hc1 : 0 ≤ √(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C) := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hC; positivity
  have hfac : 0 ≤ (((2*i+3+3).factorial:ℝ)/((2*i+3+1).factorial:ℝ))*(((2*i+3:ℕ):ℝ)+1)^2 := by positivity
  have hT2 : 0 ≤ (Ustar n)/n := by positivity
  have m1 : 13*(X i l*delay193 (Ustar n)+(Ustar n)/n*(2^(i+l)*Kr0^i*(b0*p*B)^l*(Xχ*S0n))) ≤
      13*(X i l*delay193 (Ustar n)+(Ustar n)/n*(2^(i+l)*Kr0^i*(b0*p*B)^l*(Xχ*S0n'))) := by
    have := mul_le_mul_of_nonneg_left (k1 l) hT2; linarith
  have m2 := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left m1 (by have := EulerSum.mixed_cost_pos (ν:=ν) hC; positivity :
      (0:ℝ) ≤ √(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C))) hfac)
    (oldB ν n (2*i+3) C R (Ustar n) Cl κ μ 0 (twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*Gn)*13)))
      ε b0 B Sa (n*B) (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))
      (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C) X i l) B)) (mul_nonneg (abs_nonneg b0) hw)
  have m3 := mul_le_mul_of_nonneg_left (k1 l) (by positivity :
    (0:ℝ) ≤ |b0| *((Ustar n)^2/n)*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*(Lk*mc*(a0^4*σ^2))))))
  simp only [mul_assoc] at m2 m3 e1 ⊢
  linarith

theorem srcEtaB_mono_S0 (n : ℕ) {b0 G w K L Cχ B Sg δW σ F0 S0n S0n' : ℝ} (hδ : 0 ≤ δW) (hσ : 0 ≤ σ)
    (hF0 : 0 ≤ F0) (hCχ : 0 ≤ Cχ) (h : S0n ≤ S0n') :
    srcEtaB n b0 G w K L Cχ B Sg δW σ F0 S0n ≤ srcEtaB n b0 G w K L Cχ B Sg δW σ F0 S0n' := by
  unfold srcEtaB
  have : 0 ≤ facW 0 := (zero_le_one).trans (one_le_facW 0)
  gcongr

end
end SlabHeat3D
