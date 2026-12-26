import SlabHeat3D.M4DescTest
import SlabHeat3D.M4MonoS0
import SlabHeat3D.M4KerIntNegl
import SlabHeat3D.M4RetInsS

/-!
# M4: the descent bound of the test is nonnegative

`descTestB ≥ 0` for nonnegative parameters (`descTestB_nonneg`). Along the sequence the sums of
`descTestB` enter `lastInsA` squared, so their size is controlled from both sides by `negl_descTest`
and this lemma.
-/

namespace SlabHeat3D
open Finset EulerSum
noncomputable section

theorem descTestB_nonneg (ν : ℝ) (n i l : ℕ) {ε b0 B C p Xχ Xχ' S0n Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ Kr0 : ℝ}
    {sc : ℕ → ℝ} (hε : 0 ≤ ε) (hb0 : 0 ≤ b0) (hB : 0 ≤ B) (hC : 0<C) (hp : 0 ≤ p) (hXχ : 0 ≤ Xχ)
    (hXχ' : 0 ≤ Xχ') (hS0 : 0 ≤ S0n) (hG : 0 ≤ Gn) (hSa : 0 ≤ Sa) (hσ : 0 ≤ σ) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hR : 0 ≤ R) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hLk : 0 ≤ Lk) (hmc : 0 ≤ mc) (hai : 0 ≤ ai)
    (hδ : 0 ≤ δ) (hKr0 : 0 ≤ Kr0) (hsc : ∀ i,0 ≤ sc i) (hUB : Ustar n ≤ n*B) :
    0 ≤ descTestB ν n i l ε b0 B C p Xχ Xχ' S0n Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ Kr0 sc := by
  have hpr := physRowConst_nonneg ν
  have hmC := (mixed_cost_pos (ν:=ν) hC).le
  have hQ : 0 ≤ riseQ ν C := by unfold riseQ; positivity
  have hx : 0 ≤ x00 n ν ε C B Xχ Gn := by unfold x00; positivity
  have hx' : 0 ≤ x00 n ν ε C B Xχ' Gn := by unfold x00; positivity
  have hrk : ∀ i,0 ≤ riseK n ν ε C B i := fun i => riseK_nonneg _ _ _ _ _ i
  have hX := coarseB_nonneg hrk (show 0 ≤ b0*p*B by positivity) hx
  have hX' := coarseB_nonneg hrk (show 0 ≤ b0*p*B by positivity) hx'
  have hrF := recF_nonneg (n:=n) (ν:=ν) (ε:=ε) (sc:=sc) hX hX' hb0 hp (mul_nonneg hXχ hS0) i l
  have hU0 : 0 ≤ Ustar n := by unfold Ustar; positivity
  have hg : ∀ t,0 ≤ 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*kerG Lk mc a0 σ t)) := fun t => by
    have := kerG_nonneg hLk hmc (a:=a0) (σ:=σ) t; positivity
  have hI1 : 0 ≤ ∫ t in Ustar n..n*B,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*kerG Lk mc a0 σ t)) :=
    intervalIntegral.integral_nonneg hUB fun t _ => hg t
  have hI2 : 0 ≤ ∫ t in (0)..Ustar n,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*kerG Lk mc a0 σ t)) :=
    intervalIntegral.integral_nonneg hU0 fun t _ => hg t
  have hA : ∀ l',0 ≤ twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*Gn)*13))) ε b0 B Sa (n*B)
      (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)) (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C)
      (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn)) i l' := fun l' =>
    twoA_nonneg _ _ _ (by positivity) hε hB hSa (by positivity) hX i l'
  have hbr := brk_nonneg n (le_refl (0:ℝ))
  have hd := (delay193_pos hU0).le
  have hrg := retGK_nonneg i hai hσ hδ
  have hins : ∀ m ∈ range l,0 ≤ abs b0*Real.exp (b0*B)*
      (wS σ Cs μs (2*i+3)*insB ν n (2*i+3) (m+1) Sa C (b0/n)
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn) i (l-(m+1))) (n*B)
        (twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*Gn)*13))) ε b0 B Sa (n*B)
          (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)) (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C)
          (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn)) i (l-(m+1))) B) := by
    intro m _
    have := hX i (l-(m+1))
    unfold wS insB; positivity
  unfold descTestB
  dsimp only
  have hs := sum_nonneg hins
  have hrc := Real.sqrt_nonneg (((2*i+3:ℕ):ℝ)+1)
  have h1 := hX i l; have h2 := hX' i l; have h3 := hX (i+1) l; have h4 := hA l
  have hsc1 := hsc (i+1)
  unfold newErrS oldB wS raiseCost
  positivity

end
end SlabHeat3D
