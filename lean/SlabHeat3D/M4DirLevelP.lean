import SlabHeat3D.M4DirSumODE
import SlabHeat3D.M4DirEndFace

/-!
# M4, pr:dir-energy: the main symbol of one level, summed over the legs (`hP`)

directional.tex, proof of pr:dir-energy: "On each leg the main term is then the quadratic form, on
`Y_h`, of the symbol in Lemma le:dir-strict". In `dir_level_combine` the main term is
`\sum_hW_h(X_1+2b_0(\mathcal Q-Λ))` with `X_1=τ\,\mathrm{symRD}` (transport readout), `\mathcal Q=`
`mainJ` (three-leg return) and `Λ=`mainL` (loss); by `mainQ_split` this is `\sum_hW_h(\mathrm{mainQ})`, and
(P1) on each leg (`main_P1`) gives `\le-(κτ-ζ)\sum_hW_h(1)+C\sum_hW_h(E_R)` (`level_hP`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type}

/-- **`hP` of `dir_level_combine` on the slab.** -/
theorem level_hP {ν : ℝ} (p : 0<ν) (S : Finset ι) {TE TO : ι → C(SlabWave,ℝ)}
    (hT : ∀ i,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    {τ κ bm bp : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hbm : 0 ≤ bm) (hbmp : bm ≤ bp)
    (H : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => 1+τ*b s x k) dt t ∧
      HasDerivAt (fun y => 1+τ*b t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
        -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤ -(κ*τ))
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ b' ∈ Set.Icc bm bp,∀ n ≥ N,∀ M (_ : NeZero M)
      {fE fO : ι → ℤ → Face M → ℝ},(∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) → ∀ (j : ℕ)
      (Sm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Sm.PosSemidef → ∀ (Z : Ten (SlabCoord (Site n M)) j),
      ∑ h,wLeg Sm h (τ • symRD ν T1 S c d fE fO t+(2*b') •
          (mainJ ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t-mainL ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t)) Z ≤
        -(κ*τ-ζ)*∑ h,wLeg Sm h 1 Z+C*∑ h,wLeg Sm h (faceBand R) Z := by
  obtain ⟨R,N,C,hC,hP⟩ := main_P1 p S hT T0 hc hbe hτ hbm hbmp H hζ
  refine ⟨R,N,C,hC,fun t ht hT1 b' hb' n hn M _ fE fO hfE hfO j Sm hSm Z => ?_⟩
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [← mainQ_split ν τ b' T1 S c d hfE hfO t]
  exact hP t ht hT1 b' hb' n hn M ‹_› j Sm hSm h Z

end
end SlabHeat3D
