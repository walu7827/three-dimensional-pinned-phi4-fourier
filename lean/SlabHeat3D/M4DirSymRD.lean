import SlabHeat3D.M4Ret2JFr

/-!
# M4, pr:dir-energy: the transport readout as a quantized symbol

`symRD` (the readout `[v∂_xb]-[∂_tb]` of le:dir-transport) is exactly the difference of two
quantized product symbols: position factors `∂_xc_i(t,·)`, `∂_xd_i(t,·)` against the wave-number
factors `s\,v(k)\,Ω^2T_E`, `s\,v(k)(-sΩT_O)` with `v=\sin k_1/Ω` (`nvel`), minus position factors
`∂_tc_i`, `∂_td_i` (`cT`) against `Ω^2T_E`, `-sΩT_O` (`symRD_quant`). With `symA_read` (`[b]`) and the
first line (`[λa]`) all terms of the one-leg main symbol are of the form of (P1).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- The even transport symbol is a sampled real factor: `s\,v\,Ω^2T_E`. -/
theorem vE_sample {ν : ℝ} {fE : ℤ → Face M → ℝ} {TE : SlabWave → ℝ}
    (hE : ∀ k : SlabGrid n M,perHat (wrapP fE) k=TE (gwv k)) :
    (fun β : SlabGrid n M × Bool => (waveSign β.2:ℂ)*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1))=
      sampleSym (fun s k => waveSign s*nvel ν k*(om ν k^2*TE k)) := by
  funext β
  simp only [sampleSym,hE,nvel]
  have e : (bareFrequency ν (gridPoint 0 β.1):ℂ)=(om ν (gwv β.1):ℂ) := rfl
  rw [e]
  push_cast
  rfl

/-- The odd transport symbol is a sampled real factor: `s\,v(-sΩT_O)`. -/
theorem vO_sample {ν : ℝ} {fO : ℤ → Face M → ℝ} {TO : SlabWave → ℝ}
    (hO : ∀ k : SlabGrid n M,perHat (wrapP fO) k=-Complex.I*TO (gwv k)) :
    (fun β : SlabGrid n M × Bool => (waveSign β.2:ℂ)*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1)))=
      sampleSym (fun s k => waveSign s*nvel ν k*(-(waveSign s*om ν k*TO k))) := by
  have := tauO_sample (n:=n) (M:=M) (ν:=ν) hO
  funext β
  have h1 := congrFun this β
  simp only [sampleSym] at h1 ⊢
  rw [h1,nvel]
  have e : (bareFrequency ν (gridPoint 0 β.1):ℂ)=(om ν (gwv β.1):ℂ) := rfl
  rw [e]
  push_cast
  rfl

variable {ι : Type}

/-- **The transport readout is quantized**: `symRD=[\,∂_xb\cdot sv\,]-[\,∂_tb\,]` in the product form. -/
theorem symRD_quant (ν T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) {fE fO : ι → ℤ → Face M → ℝ}
    {TE TO : ι → SlabWave → ℝ} (hTE : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k))
    (hTO : ∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) (t : ℝ) :
    symRD (n:=n) (M:=M) ν T1 S c d fE fO t=
      quantSymC (gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t)
        (fun p s k => waveSign s*nvel ν k*aB ν S TE TO p s k)-
      quantSymC (gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t) (aB ν S TE TO) := by
  unfold quantSymC symRD
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_sub_distrib]
  conv_lhs => rw [← Finset.sum_attach S]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [gB,aB,if_true,Bool.false_eq_true,if_false]
  unfold rdX rdZ
  dsimp only
  rw [vE_sample (hTE i i.2),vO_sample (hTO i i.2),tauE_sample (hTE i i.2),tauO_sample (hTO i i.2)]
  abel

end
end SlabHeat3D
