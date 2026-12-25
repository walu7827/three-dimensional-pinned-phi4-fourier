import SlabHeat3D.M4DirVecLeg
import SlabHeat3D.M4DirMainP1

/-!
# M4, pr:dir-energy: the correction `K_c(t)` on the slab

`K_c(t)=c_0\sum_rP_{φ_r(t)}H_r`, `φ_r=φ_{r_0}φ_{r_1}φ_{r_2}` the position factors of the second line
and `H_r` bounded. Away from the corner `T_1` it is differentiable in time entrywise with
`K_c'=c_0\sum_rP_{∂_tφ_r}H_r` (`kc_deriv`, `phi3_tderiv`), and `|y^TK_cy|`, `|y^T\mathrm{sym}K_c'y|` are
`\le|c_0|\,|R|\,G_\cdot G_H|y|^2` with `G_φ=G^3`, `G_t=3C_tG^2` from the bounds of `φ` and of `∂_tφ`
(`phiW_ok`, `gB_reg_gen` with `cT_slice`) (`kc_slab`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator

variable {ι : Type}

/-- **The correction `K_c(t)` on the slab.** -/
theorem kc_slab (S : Finset ι) {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (GH : ℝ) :
    ∃ Gφ Gt : ℝ,0 ≤ Gφ ∧ 0 ≤ Gt ∧ ∀ (n M : ℕ) [NeZero M]
      (H : (Fin 3 → Option ({i // i ∈ S} × Bool)) → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      (∀ r,‖H r‖ ≤ GH) → ∀ τ ∈ Set.Icc (0:ℝ) 1,∀ t ∈ Set.Icc 0 T0,t ≠ T1 → ∀ c0 : ℝ,
      EDeriv (fun t => c0 • ∑ r,posJ (n:=n) (M:=M)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*H r)
        (c0 • ∑ r,posJ (n:=n) (M:=M) (fun x => phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
          phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
          phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x)*H r) t ∧
      (∀ y,|bil (c0 • ∑ r,posJ (n:=n) (M:=M)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*H r) y y| ≤
        |c0| * (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool))*(Gφ*GH))*∑ x,y x^2) ∧
      (∀ y,|bil (symP (c0 • ∑ r,posJ (n:=n) (M:=M) (fun x => phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
          phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
          phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x)*H r)) y y| ≤
        |c0| * (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool))*(Gt*GH))*∑ x,y x^2) := by
  classical
  obtain ⟨L,G,hL,hG,hphi⟩ := phiW_ok S T0 hc
  -- the bound of the time derivative of the cut factors
  have hsl : ∀ i,_ ∧ _ := fun i => ⟨cT_slice (hc i).1 T0,cT_slice (hc i).2 T0⟩
  obtain ⟨Ct,hCt,hgB⟩ := gB_reg_gen S T0 (c:=fun i => cT T1 (c i)) (d:=fun i => cT T1 (d i))
    (c1:=fun i t x => cX (cT T1 (c i)) t x) (d1:=fun i t x => cX (cT T1 (d i)) t x)
    (fun i t x => ⟨((hsl i).1.1 t x).1,((hsl i).2.1 t x).1⟩)
    (fun i => by
      obtain ⟨C1,hC1,h1⟩ := (hsl i).1.2
      obtain ⟨C2,hC2,h2⟩ := (hsl i).2.2
      refine ⟨max C1 C2,le_max_of_le_left hC1,fun t ht x hx => ?_⟩
      obtain ⟨a1,a2,-⟩ := h1 t ht x hx
      obtain ⟨b1,b2,-⟩ := h2 t ht x hx
      exact ⟨a1.trans (le_max_left _ _),a2.trans (le_max_left _ _),b1.trans (le_max_right _ _),
        b2.trans (le_max_right _ _)⟩)
  refine ⟨G^3,3*(Ct*G^2),by positivity,by positivity,?_⟩
  intro n M _ H hH τ hτ t ht htT c0
  have hφ : ∀ q,∀ x ∈ Set.Icc (0:ℝ) 1,|phiW τ S c d t q x| ≤ G := fun q x hx => ((hphi t ht τ hτ q).2 x hx)
  have hφt : ∀ q,∀ x ∈ Set.Icc (0:ℝ) 1,|phiWt τ T1 S c d t q x| ≤ Ct := by
    intro q x hx
    rcases q with _|q
    · simp only [phiWt,abs_zero]; exact hCt
    · simp only [phiWt]
      rw [abs_mul,abs_of_nonneg hτ.1]
      have := ((hgB t ht).2 q x hx)
      calc τ*|gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t q x| ≤ 1*Ct :=
            mul_le_mul hτ.2 this (abs_nonneg _) zero_le_one
        _ = Ct := one_mul _
  refine ⟨kc_deriv (fun r x => phi3_tderiv τ S hc htT r x) H c0,fun y => ?_,fun y => ?_⟩
  · refine (kc_bil_le (by positivity) (fun r x hx => ?_) hH c0 y).1
    rw [abs_mul,abs_mul]
    have a0 := hφ (r 0) x hx
    have a1 := hφ (r 1) x hx
    have a2 := hφ (r 2) x hx
    calc |phiW τ S c d t (r 0) x| * |phiW τ S c d t (r 1) x| * |phiW τ S c d t (r 2) x| ≤ G*G*G :=
          mul_le_mul (mul_le_mul a0 a1 (abs_nonneg _) hG) a2 (abs_nonneg _) (by positivity)
      _ = G^3 := by ring
  · refine (kc_bil_le (by positivity) (fun r x hx => ?_) hH c0 y).2
    have a0 := hφ (r 0) x hx
    have a1 := hφ (r 1) x hx
    have a2 := hφ (r 2) x hx
    have b0 := hφt (r 0) x hx
    have b1 := hφt (r 1) x hx
    have b2 := hφt (r 2) x hx
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul]
    have p1 : |phiWt τ T1 S c d t (r 0) x| * |phiW τ S c d t (r 1) x| * |phiW τ S c d t (r 2) x| ≤ Ct*G*G :=
      mul_le_mul (mul_le_mul b0 a1 (abs_nonneg _) hCt) a2 (abs_nonneg _) (by positivity)
    have p2 : |phiW τ S c d t (r 0) x| * |phiWt τ T1 S c d t (r 1) x| * |phiW τ S c d t (r 2) x| ≤ G*Ct*G :=
      mul_le_mul (mul_le_mul a0 b1 (abs_nonneg _) hG) a2 (abs_nonneg _) (by positivity)
    have p3 : |phiW τ S c d t (r 0) x| * |phiW τ S c d t (r 1) x| * |phiWt τ T1 S c d t (r 2) x| ≤ G*G*Ct :=
      mul_le_mul (mul_le_mul a0 a1 (abs_nonneg _) hG) b2 (abs_nonneg _) (by positivity)
    nlinarith

end SlabHeat3D
