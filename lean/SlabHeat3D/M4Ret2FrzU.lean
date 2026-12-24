import SlabHeat3D.M4Ret2FrzT

/-!
# M4, le:dir-return second line: far and cut conditions for the whole frozen family

`frozen_pieces` for the pieces of `[b]` and `one_far`, `one_cut` for the identity piece give the
far and cut hypotheses of `ret2_fullF` for every `r` (`PW_far_cut`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type}

theorem PW_far_cut {ν : ℝ} (hν : 0<ν) (R : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Qs cs : ℝ,0 ≤ Qs ∧ 0<cs ∧ ∀ (n M : ℕ) [NeZero M],2*R<n+1 → ∀ (S : Finset ι)
      (fE fO : ι → ℤ → Face M → ℝ) (TE TO : ι → SlabWave → ℝ),
      (∀ i ∈ S,KLoc R A (fE i) ∧ KLoc R A (fO i)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
      (∀ r (k : ℕ),‖(PW (freeRoot n M hν) S fE fO r-
          polMat (sampleC (n:=n) (M:=M) (fun b => rcw (gW ν S TE TO r b))))*farP k‖ ≤ Qs*Real.exp (-cs*k)) ∧
      (∀ r (k' k : ℕ),k' ≤ k → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*
          PW (freeRoot n M hν) S fE fO r*farP k‖ ≤ Qs*Real.exp (-cs*((k:ℝ)-k'))) := by
  obtain ⟨Qs,cs,hQs,hcs,h⟩ := frozen_pieces hν R hA
  refine ⟨Qs,cs,hQs,hcs,fun n M _ hR S fE fO TE TO hK pE pO => ⟨fun r k => ?_,fun r k' k hk => ?_⟩⟩
  · rcases r with _ | ⟨⟨i,hi⟩,o⟩
    · have := one_far (n:=n) (M:=M) k
      simp only [PW,gW]; rw [this]; positivity
    · obtain ⟨e1,e2,-,-⟩ := h n M hR (fE i) (fO i) (TE i) (TO i) (hK i hi).1 (hK i hi).2 (pE i hi) (pO i hi)
      cases o
      · exact e1 k
      · exact e2 k
  · rcases r with _ | ⟨⟨i,hi⟩,o⟩
    · simp only [PW]; rw [one_cut hk,norm_zero]; positivity
    · obtain ⟨-,-,c1,c2⟩ := h n M hR (fE i) (fO i) (TE i) (TO i) (hK i hi).1 (hK i hi).2 (pE i hi) (pO i hi)
      cases o
      · exact c1 k' k
      · exact c2 k' k

end
end SlabHeat3D
