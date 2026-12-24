import SlabHeat3D.M4Ret2TenW

/-!
# M4, le:dir-return second line: the corrected one-leg remainder

With `K=∑_rφ_rH_r` and `B=(energyDrift U)^T`, the one-leg form of `B^TK+KB+∑_rφ_r[J,H_r]` (the
correction's derivative plus the commutator of the second line) is at most
`|ι|(ζ\|y\|^2+C\|E_Ry\|^2)` (`comm_JH`) plus the generator perturbation bound `pert_face` with `‖K‖`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator

theorem bil_sum {X ι : Type*} [Fintype X] (s : Finset ι) (A : ι → Matrix X X ℝ) (y z : X → ℝ) :
    bil (∑ r ∈ s,A r) y z=∑ r ∈ s,bil (A r) y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,bil_add,ih]

/-- **The corrected one-leg remainder of the second line.** -/
theorem corr_leg {ν : ℝ} (hν : 0<ν) {L G GH : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) (hGH : 0 ≤ GH) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) {ι : Type} [Fintype ι] (φ : ι → ℝ → ℝ),
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ H : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
      (∀ r v,∑ x,(H r *ᵥ v) x^2 ≤ GH^2*∑ x,v x^2) →
      ∀ {U U1 : Matrix (Site n M) (Site n M) ℝ},Uᵀ=U → ∀ {e Ld s δ : ℝ},0<s → 0 ≤ Ld → ‖U-U1‖ ≤ e →
      (∀ x y,|(U1-bareRoot ν n M) x y| ≤ Ld*Real.exp (-s*faceDist x y)) → 0<δ →
      ∀ y,
      let K := ∑ r,posJ (n:=n) (M:=M) (φ r)*H r
      let B := (energyDriftMatrix U)ᵀ
      bil (Bᵀ*K+K*B+∑ r,posJ (φ r)*(perGen ν n M*H r-H r*perGen ν n M)) y y ≤
        Fintype.card ι*(ζ*∑ x,y x^2+C*bil (faceBand R) y y)+
        ‖K‖*(δ*wsum (fun _ => 1) y+δ⁻¹*(4*e^2*wsum (fun _ => 1) y+
          (4*(Ld*faceC s)^2+8)*wsum (fun x => Real.exp (-s*faceDepth x)) y)) := by
  obtain ⟨R,N,C,hC,hJ⟩ := comm_JH hν hL hG0 hGH hζ
  refine ⟨R,N,C,hC,fun n hn M _ ι _ φ hφL hφG H hH U U1 hU e Ld s δ hs hLd he hX hδ y => ?_⟩
  intro K B
  have e0 := corr_split hν hU φ H
  simp only at e0
  rw [e0,bil_add,bil_sum]
  have h1 : ∑ r,bil ((posJ (φ r)*perGen ν n M-perGen ν n M*posJ (φ r))*H r) y y ≤
      Fintype.card ι*(ζ*∑ x,y x^2+C*bil (faceBand R) y y) := by
    calc _ ≤ ∑ _r : ι,(ζ*∑ x,y x^2+C*bil (faceBand R) y y) :=
          sum_le_sum fun r _ => (le_abs_self _).trans (hJ n hn M _ (φ r) (hφL r) (hφG r) (H r) (hH r) y)
      _=_ := by rw [sum_const,card_univ,nsmul_eq_mul]
  have h2 := pert_face K U U1 (bareRoot ν n M) hs hLd he hX hδ y
  simp only at h2
  linarith [le_abs_self (bil ((rootPert (U-bareRoot ν n M)-faceGamma)ᵀ*K+K*(rootPert (U-bareRoot ν n M)-faceGamma)) y y)]

end SlabHeat3D
