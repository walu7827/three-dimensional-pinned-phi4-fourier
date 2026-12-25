import SlabHeat3D.M4DirMainP1
import SlabHeat3D.M4DirSymRD

/-!
# M4, pr:dir-energy: the one-leg main operator split into the pieces of the energy

The main operator `mainQ` of (P1) (`main_P1`) is the transport readout plus `2b_0` times the
return minus the loss: `mainQ=τ\,\mathrm{symRD}+2b_0(\mathcal Q-Λ)` (`mainQ_split`), with
`\mathcal Q=6\sum_r[φ_{r_0}φ_{r_1}φ_{r_2}]\,J_{\lim}` the quantized three-leg return (le:dir-return,
second line, eq:dir-J) and `Λ=[λa]` the quantized loss (first line). These are the matrices `X_1`, `Q`,
`Λ` of `dir_level_combine`, so its hypothesis `hP` is `main_P1`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ι : Type}

/-- The quantized three-leg return `\mathcal Q`. -/
def mainJ (ν τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (t : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (6:ℝ) • ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      quantSymC (ι:=Unit) (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
        (fun _ s k => jLim ν (fun l => gW ν S TE TO (r l)) s k)

/-- The quantized loss `Λ=[λa]`. -/
def mainL (ν τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (t : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
      (fun q s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) q s k*loss208 ν k)

/-- **`mainQ=τ\,\mathrm{symRD}+2b_0(\mathcal Q-Λ)`.** -/
theorem mainQ_split (ν τ b' T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) {fE fO : ι → ℤ → Face M → ℝ}
    {TE TO : ι → SlabWave → ℝ} (hTE : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k))
    (hTO : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) (t : ℝ) :
    mainQ (n:=n) (M:=M) ν τ b' T1 S c d TE TO t=
      τ • symRD ν T1 S c d fE fO t+(2*b') • (mainJ ν τ S c d TE TO t-mainL ν τ S c d TE TO t) := by
  rw [symRD_quant ν T1 S c d hTE hTO t]
  rfl

end
end SlabHeat3D
