import SlabHeat3D.M4GrLoc

/-!
# M4: the last line of le:gr-loc in the absorbed form used by le:gr-sum

growing.tex, proof of le:gr-sum:
> The work of the insertions at level `i` is `-A_i` up to `δ_1j_iN_i` by the last line of
> Lemma le:gr-loc … Since `A_i≥cj_iN_i`, the error `δ_1j_iN_i` is absorbed in `δ_1A_i`.

`gr_loc_fourth_abs`: with `A=b_0⟨Z,Λ_{[j]}Z⟩` and any `Y` (in use `Y=𝒫_jZ`),
`b_0⟨Z,Y⟩≤-(1-δ)A+b_0‖Z‖‖Y-(D_T)_{[j]}Z‖`, `δ=(D/l_0)(1+T)^{-1/6}`; `l_0` is the
lower constant of `Lam_bounds` (le:lambda: `cj‖Z‖²≤⟨Z,Λ_{[j]}Z⟩`).
-/

namespace SlabHeat3D
open Finset Tensor

theorem gr_loc_fourth_abs {ν : ℝ} (p : 0<ν) :
    ∃ D l₀ : ℝ,0 ≤ D ∧ 0<l₀ ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T → ∀ {b0 : ℝ},0 ≤ b0 →
      ∀ {j : ℕ} (Z Y : Ten (SlabCoord (Site n M)) j),
      b0*inner ℝ Z Y ≤ -(1-D/l₀*(1+T)^(-(1:ℝ)/6))*(b0*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))+
        b0*(‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖) := by
  obtain ⟨D,hD,h4⟩ := gr_loc_fourth p
  obtain ⟨l₀,l₁,hl₀,hL⟩ := Lam_bounds p
  refine ⟨D,l₀,hD,hl₀,fun n M _ T hT b0 hb j Z Y => ?_⟩
  have h := h4 n M hT Z Y
  have hl := (hL n M Z).1
  have hT6 : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have e : j*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 ≤ D/l₀*(1+T)^(-(1:ℝ)/6)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    have : D/l₀*(1+T)^(-(1:ℝ)/6)*(j*l₀*‖Z‖^2)=j*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have h' := (le_abs_self _).trans h
  have key : inner ℝ Z Y ≤ -(1-D/l₀*(1+T)^(-(1:ℝ)/6))*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+
      ‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖ := by linarith
  calc b0*inner ℝ Z Y ≤ b0*(-(1-D/l₀*(1+T)^(-(1:ℝ)/6))*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+
        ‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖) := mul_le_mul_of_nonneg_left key hb
    _ = _ := by ring

end SlabHeat3D
