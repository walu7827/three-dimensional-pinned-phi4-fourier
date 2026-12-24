import SlabHeat3D.M4Ret2FrzP

/-!
# M4, le:dir-return second line: the frozen pieces against the sampled symbols

directional.tex, proof of le:dir-return: the even frozen piece `realMat\,F(\mathrm{midK}_1f_E)0` and the
odd one `realMat\,F\,0(\mathrm{midK}_1f_O)` are, on the far columns, the sampled multipliers
`[Ω^2T_E]` and `[-sΩT_O]` (the wave-number factors `aB` of `[b]`), and have small far-from-near blocks:
`frozen_pieces`. This is `frozen_far` with one kernel switched off, the periodic realization being the
sampled multiplier (`per_real_polMat`) with the factors read by `tauE_sample`, `tauO_sample`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem midK_zeroK (c : ℝ → ℝ) : midK n c (fun (_ : ℤ) (_ : Face M) => (0:ℝ))=0 := by
  ext l l'; simp [midK]

theorem perHat_zero' (k : SlabGrid n M) : perHat (n:=n) (M:=M) (wrapP (fun (_ : ℤ) (_ : Face M) => (0:ℝ))) k=0 := by
  simp [perHat,wrapP]

theorem polE_eq {ν : ℝ} (hν : 0<ν) {fE : ℤ → Face M → ℝ} {TE : SlabWave → ℝ}
    (hE : ∀ k : SlabGrid n M,perHat (wrapP fE) k=TE (gwv k)) :
    realMat (bareRoot ν n M) (perK (wrapP fE)) (perK (wrapP (fun (_ : ℤ) (_ : Face M) => (0:ℝ))))=
      polMat (sampleSym (fun _ k => om ν k^2*TE k)) := by
  rw [per_real_polMat hν,← tauE_sample hE]
  congr 1; funext β; rw [perHat_zero']; ring

theorem polO_eq {ν : ℝ} (hν : 0<ν) {fO : ℤ → Face M → ℝ} {TO : SlabWave → ℝ}
    (hO : ∀ k : SlabGrid n M,perHat (wrapP fO) k=-Complex.I*TO (gwv k)) :
    realMat (bareRoot ν n M) (perK (wrapP (fun (_ : ℤ) (_ : Face M) => (0:ℝ)))) (perK (wrapP fO))=
      polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO k))) := by
  rw [per_real_polMat hν,← tauO_sample hO]
  congr 1; funext β; rw [perHat_zero']; ring

/-- **The frozen pieces against the sampled symbols** (proof of le:dir-return, second line). -/
theorem frozen_pieces {ν : ℝ} (hν : 0<ν) (R : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Qs cs : ℝ,0 ≤ Qs ∧ 0<cs ∧ ∀ (n M : ℕ) [NeZero M],2*R<n+1 → ∀ (fE fO : ℤ → Face M → ℝ)
      (TE TO : SlabWave → ℝ),KLoc R A fE → KLoc R A fO →
      (∀ k : SlabGrid n M,perHat (wrapP fE) k=TE (gwv k)) →
      (∀ k : SlabGrid n M,perHat (wrapP fO) k=-Complex.I*TO (gwv k)) →
      (∀ k : ℕ,‖(realMat (freeRoot n M hν) (midK n (fun _ => 1) fE) 0-
          polMat (sampleSym (fun _ k => om ν k^2*TE k)))*farP k‖ ≤ Qs*Real.exp (-cs*k)) ∧
      (∀ k : ℕ,‖(realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) fO)-
          polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO k))))*farP k‖ ≤ Qs*Real.exp (-cs*k)) ∧
      (∀ k' k : ℕ,‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*
          realMat (freeRoot n M hν) (midK n (fun _ => 1) fE) 0*farP k‖ ≤ Qs*Real.exp (-cs*((k:ℝ)-k'))) ∧
      (∀ k' k : ℕ,‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*
          realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) fO)*farP k‖ ≤ Qs*Real.exp (-cs*((k:ℝ)-k'))) := by
  obtain ⟨Qs,cs,hQs,hcs,h⟩ := frozen_far hν R hA
  refine ⟨Qs,cs,hQs,hcs,fun n M _ hR fE fO TE TO hE hO pE pO => ?_⟩
  have z := kloc_zero (M:=M) R hA
  obtain ⟨e1,c1⟩ := h n M hR fE (fun _ _ => 0) hE z
  obtain ⟨e2,c2⟩ := h n M hR (fun _ _ => 0) fO z hO
  rw [midK_zeroK,polE_eq hν pE] at e1
  rw [midK_zeroK] at c1 c2
  rw [midK_zeroK,polO_eq hν pO] at e2
  exact ⟨e1,e2,c1,c2⟩

end
end SlabHeat3D
