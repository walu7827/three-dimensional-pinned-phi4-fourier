import SlabHeat3D.M4Ret2Full

/-!
# M4, le:dir-return second line: the corrected remainder on the tensor

`corr_leg` written as a matrix inequality `X≤α I+βE_R+γ\,\mathrm{diag}(e^{-s\,\mathrm{depth}})` and lifted to
every leg of a tensor with any psd weight on the other legs (`leg_lift`), `corr_ten`. With `S_n` the
corrected weight and `Y_h` of `ret2_full`, this controls `6b_0∑_h⟨Y_h,(∑φ[J,H])_hY_h⟩+∑_hW_h(B^TK+KB)`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator

/-- **The corrected second-line remainder on every leg of a tensor.** -/
theorem corr_ten {ν : ℝ} (hν : 0<ν) {L G GH : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) (hGH : 0 ≤ GH) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) {ι : Type} [Fintype ι] (φ : ι → ℝ → ℝ),
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ H : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
      (∀ r v,∑ x,(H r *ᵥ v) x^2 ≤ GH^2*∑ x,v x^2) →
      ∀ {U U1 : Matrix (Site n M) (Site n M) ℝ},Uᵀ=U → ∀ {e Ld s δ : ℝ},0<s → 0 ≤ Ld → ‖U-U1‖ ≤ e →
      (∀ x y,|(U1-bareRoot ν n M) x y| ≤ Ld*Real.exp (-s*faceDist x y)) → 0<δ →
      ∀ {Sn : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sn.PosSemidef →
      ∀ {j : ℕ} (h : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      let K := ∑ r,posJ (n:=n) (M:=M) (φ r)*H r
      let B := (energyDriftMatrix U)ᵀ
      wLeg Sn h (Bᵀ*K+K*B+∑ r,posJ (φ r)*(perGen ν n M*H r-H r*perGen ν n M)) Z ≤
        wLeg Sn h ((Fintype.card ι*ζ+‖K‖*(δ+δ⁻¹*(4*e^2))) • 1+(Fintype.card ι*C) • faceBand R+
          (‖K‖*(δ⁻¹*(4*(Ld*faceC s)^2+8))) • wdiag (fun x => Real.exp (-s*faceDepth x))) Z := by
  obtain ⟨R,N,C,hC,hJ⟩ := corr_leg hν hL hG0 hGH hζ
  refine ⟨R,N,C,hC,fun n hn M _ ι _ φ hφL hφG H hH U U1 hU e Ld s δ hs hLd he hX hδ Sn hS j h Z => ?_⟩
  intro K B
  unfold wLeg
  refine leg_lift (fun _ => Sn) (fun _ => hS) h _ _ (fun v => ?_) Z
  have := hJ n hn M _ φ hφL hφG H hH hU hs hLd he hX hδ v
  simp only at this
  have e1 : bil (Bᵀ*K+K*B+∑ r,posJ (φ r)*(perGen ν n M*H r-H r*perGen ν n M)) v v ≤
      bil ((Fintype.card ι*ζ+‖K‖*(δ+δ⁻¹*(4*e^2))) • 1+(Fintype.card ι*C) • faceBand R+
          (‖K‖*(δ⁻¹*(4*(Ld*faceC s)^2+8))) • wdiag (fun x => Real.exp (-s*faceDepth x))) v v := by
    conv_rhs => rw [bil_add,bil_add,bil_smul,bil_smul,bil_smul,← wsum_bil,bil_one_wsum]
    have e2 : ∑ x,v x^2=wsum (fun _ => 1) v := by rw [← bil_one_wsum,bil_one_sq]
    rw [e2] at this
    linarith
  exact e1

end SlabHeat3D
