import SlabHeat3D.M4NewestTime
import SlabHeat3D.M4GrSumLevel
import SlabHeat3D.M4RiseSq

/-!
# M4: the recursion in the factorial norm

growing.tex works in "the factorial tensor norm `‖·‖_j`", `‖X‖_j^2=j!⟨X,X⟩` (propagator.tex:
`⟨O_jH,O_jK⟩_μ=j!⟨H,M_jK⟩`), so `N_i=‖Z_i‖^2_{j_i}`. The recursion is linear, so the
rescaled levels `Ẑ_i=w_iZ_i` (`w_i=√(j_i!)`) solve the same recursion with the rise
`(w_{i+1}/w_i)R_i` and the source `w_0 src` (`recZ_scale`); the plain inner product of the
`Ẑ_i` is the factorial one.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem levelZ_scale (A Pc : V →L[ℝ] V) (b0 c : ℝ) (g g' : ℕ → ℝ → V) (hg : ∀ l r,g' l r=c • g l r) :
    ∀ l r,levelZ A Pc b0 g' l r=c • levelZ A Pc b0 g l r
  | 0,r => by
    simp only [levelZ]
    rw [← duh_smul]; congr 1; funext u; exact hg 0 u
  | l+1,r => by
    simp only [levelZ]
    rw [← duh_smul]; congr 1; funext u
    rw [hg,levelZ_scale A Pc b0 c g g' hg l u,map_smul,smul_comm b0 c,← smul_add]
end

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]

/-- **The recursion in rescaled levels**: with `w_i≠0`, `Ẑ_{i,l}=w_iZ_{i,l}` solves the
recursion with rise `(w_{i+1}/w_i)R_i` and source `w_0 src`. -/
theorem recZ_scale (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0)
    (w : ℕ → ℝ) (hw : ∀ i,w i ≠ 0) :
    ∀ i l r,recZ A Pc (fun i => (w (i+1)/w i) • Rs i) b0 (fun r => w 0 • src r) i l r=w i • recZ A Pc Rs b0 src i l r
  | 0,l,r => by
    simp only [recZ]
    refine levelZ_scale _ _ _ _ _ _ (fun l r => ?_) l r
    split_ifs <;> simp
  | i+1,l,r => by
    simp only [recZ]
    refine levelZ_scale _ _ _ _ _ _ (fun l r => ?_) l r
    rw [ContinuousLinearMap.smul_apply,recZ_scale A Pc Rs b0 src w hw i l r,map_smul,smul_smul,
      div_mul_cancel₀ _ (hw i)]

end SlabHeat3D.FiniteMin

namespace SlabHeat3D.FiniteMin
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]

theorem sumZ_scale (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0) (P : ℕ)
    (w : ℕ → ℝ) (hw : ∀ i,w i ≠ 0) (i : ℕ) (r : ℝ) :
    sumZ A Pc (fun i => (w (i+1)/w i) • Rs i) b0 (fun r => w 0 • src r) P i r=w i • sumZ A Pc Rs b0 src P i r := by
  simp only [sumZ,recZ_scale A Pc Rs b0 src w hw,Finset.smul_sum]

end SlabHeat3D.FiniteMin
