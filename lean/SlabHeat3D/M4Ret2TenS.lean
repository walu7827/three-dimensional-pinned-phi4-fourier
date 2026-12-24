import SlabHeat3D.M4Ret2TenI

/-!
# M4, le:dir-return, second line on the tensor

directional.tex, proof of le:dir-return: with `Y_h=S_{≠h}^{1/2}Z` and the factor six,
`⟨(∫_0^TG_t)Z,Z⟩=6∑_h(∑_{\vec r}⟨[\frac16\mathcal J_{\vec r}]_hY_h,Y_h⟩+⟨Y_h,(∑φ_{\vec r}[J,H_{\vec r}])_hY_h⟩)`
up to six times the one-leg errors of `ret2_sym`, for any one-leg bound `E_h(Y)` of the open weighted
kernel against the frozen torus cut return (supplied by `ret2_leg`) (`ret2_ten`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **le:dir-return, second line, on the tensor.** -/
theorem ret2_ten {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ)
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hφ : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|)
    (hφb : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M →
      ∀ {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef →
      ∀ (Dt : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (Ur : Matrix (Site n M) (Site n M) ℝ) (i : ℕ)
        (Z : Ten (SlabCoord (Site n M)) (2*i+4)) (Ef : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4) → ℝ),
      (∀ h Y,‖legOp ((∫ t in (0)..T,kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ)-
        ∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          cut3 ν (fun l b => rcw (g (r l) b)) T) h Y‖ ≤ Ef h Y) →
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Sw Dt Ur i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
              (fun _ s k => jLim ν (fun l => g (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        6*∑ h,(‖Y h‖*Ef h (Y h)+∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
            (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) h (Y h)‖*‖Y h‖)+
          (ζ*‖Y h‖^2+C*inner ℝ (legOp (faceBand R) h (Y h)) (Y h))+D*(1+T)^(-(1:ℝ)/6)*‖Y h‖^2) := by
  obtain ⟨D,hD0,hD⟩ := ret2_sym p φ g hL hG hφ hφb w hLg hLh hg
  refine ⟨D,hD0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := hD hT hζ
  refine ⟨R,N,C,hC0,fun n hn M _ Nr h1 h2 Sw hS Dt Ur i Z Ef hE => ?_⟩
  obtain ⟨Y,hY,hY2,he⟩ := retG_factor hS Dt Ur i T Z
  refine ⟨Y,hY,hY2,?_⟩
  rw [he,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)) (by norm_num)
  have b := hR n hn M ‹_› h1 h2 _ h (Y h) (hE h (Y h))
  rw [← sub_sub]
  exact b

end
end SlabHeat3D
