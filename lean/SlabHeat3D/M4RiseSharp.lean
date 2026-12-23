import SlabHeat3D.M4RiseId
import SlabHeat3D.M4RiseScaled
import SlabHeat3D.M4LamLower
import SlabHeat3D.M4LevelSumFn
import SlabHeat3D.M4RecScale
import SlabHeat3D.M4GrLoc3

/-!
# M4: the rise work of the summed tensors (le:gr-sum, third line of le:gr-loc)

growing.tex, proof of le:gr-sum: "For the summed tensors, the identity above holds with `Z_i`
in place of `Z_{i,l}` and contains all cross terms between different insertion numbers. […]
the descent from level `i+1` is `A_i` up to the same error by the third line."

In the factorial norms (`w_i=√((2i+4)!)`, `recZ_scale`) the rise work of the summed tensors
is `b_0⟨Ẑ_i,(∫_0^TG)Ẑ_i⟩` up to `w_i‖Ẑ_i‖∑_le_l` (`rise_scaled_le`, with `e_l` the bound of
`desc_rec` for `Z_{i+1,l}`), and `∫_0^TG=(6∫_0^TKU^*)_{[j]}` (`cSum_integral`) is `Λ_{[j]}` up to
the third line of le:gr-loc; with `b_0≥0` this is `hrise` of `gr_sum_levels_fn` (`rise_sharp`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The factorial weights `w_i=√((2i+4)!)`. -/
def facW (i : ℕ) : ℝ := √((2*i+4).factorial:ℝ)

theorem facW_pos (i : ℕ) : 0<facW i := Real.sqrt_pos.2 (by exact_mod_cast (2*i+4).factorial_pos)

theorem facW_sq (i : ℕ) : facW i^2=((2*i+4).factorial:ℝ) := Real.sq_sqrt (by positivity)

/-- The summed tensor `Z_i(r)=∑_{l≤P}Z_{i,l}(r)` of the slab recursion. -/
def slabSum (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) : Ten J (2*i+4) :=
  ∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r

/-- **The rise work of the summed rescaled tensors.** With `‖nε𝖣^↓Z_{i+1,l}(r)+b_0GZ_{i,l}(r)‖≤e_l`
and the third line of le:gr-loc in the form
`⟨Ẑ,(6∫_0^TKU^*)_{[j]}Ẑ⟩≤(1+δ)⟨Ẑ,Λ_{[j]}Ẑ⟩+η_L`:
`⟨Ẑ_{i+1},R̂_iẐ_i⟩≤(1+δ)b_0⟨Ẑ_i,Λ_{[j]}Ẑ_i⟩+b_0η_L+w_i‖Ẑ_i‖∑_le_l`. -/
theorem rise_sharp (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) {T δ ηL : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b0)
    (e : ℕ → ℝ)
    (hE : ∀ l ∈ range (P+1),‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e l)
    (hloc : inner ℝ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (cSum (j:=2*i+4) ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203 U t)
          (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) ≤
      (1+δ)*inner ℝ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+ηL) :
    let A := fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1
    let Pc := fun i => grP U H a τ z (2*i+4)
    let Rs' := fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))
    let src' := fun r => facW 0 • (χ r • S0)
    inner ℝ (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P (i+1) r)
        (Rs' i (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)) ≤
      (1+δ)*(b0*inner ℝ (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)
        (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)))+
      (b0*ηL+facW i*(‖sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r‖*∑ l ∈ range (P+1),e l)) := by
  intro A Pc Rs' src'
  set Rs := fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)
  set src := fun r => χ r • S0
  have hw : ∀ i,facW i ≠ 0 := fun i => (facW_pos i).ne'
  rw [sumZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P facW hw (i+1) r,
    sumZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P facW hw i r]
  set y := sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P (i+1) r
  set x := sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P i r
  set G := ∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))
  have hy : y=∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r := rfl
  have hx : x=∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r := rfl
  have hEs : ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) y+b0 • G x‖ ≤ ∑ l ∈ range (P+1),e l := by
    rw [hy,hx,map_sum,map_sum,smul_sum,smul_sum,← sum_add_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum hE)
  have h1 := rise_scaled_le U⁻¹ (2*i+3) x y ((n:ℝ)*ε) b0 G (facW_pos i) (facW_sq i)
    (by rw [show 2*i+3+3=2*(i+1)+4 by ring]; exact facW_sq (i+1)) hEs
  have hG : ∀ v : Ten J (2*i+4),G v=cSum (j:=2*i+4) ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203 U t) v :=
    fun v => cSum_integral (EulerSum.return_cont203 U) T hT v
  rw [hG] at h1
  have hxs : slabSum hν hε hs b0 H sc a τ z χ S0 P i r=x := rfl
  have h2 := mul_le_mul_of_nonneg_left hloc hb
  rw [hxs] at h2
  rw [norm_smul,Real.norm_of_nonneg (facW_pos i).le] at h1 ⊢
  linarith

end

/-- **le:gr-loc, third line, in the form used for the rise work**: with `cj‖Z‖²≤⟨Z,Λ_{[j]}Z⟩`
(`lam_lower`) the relative error `jD(1+T)^{-1/6}‖Z‖²` of `gr_loc_third` is
`D(1+T)^{-1/6}/c` times `⟨Z,Λ_{[j]}Z⟩`. -/
theorem loc3_form {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q D cl : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {T : ℝ},0 ≤ T → ∀ {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},
      (∀ i l,‖legOp (EulerSum.layerP (M:=M) l) i Z‖ ≤ m) →
      inner ℝ Z (cSum ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z) ≤
        (1+D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+
        (‖Z‖*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
          2*(1/ν)^6*((2*R+2)*m)))))+
        (cutErrT ν 0 N j ‖Z‖ ‖cSum (perGen ν n M) Z‖+cutErrT ν T N j ‖Z‖ ‖cSum (perGen ν n M) Z‖)) := by
  obtain ⟨K,c,Q,D,hK,hc,hQ,hD,h3⟩ := gr_loc_third hν
  obtain ⟨cl,hcl,hl⟩ := lam_lower hν
  refine ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,fun n M _ ε hε hs T hT N hn hM R j Z m hm => ?_⟩
  have h := h3 n M hε hs hT hn hM R Z hm
  have hlo := hl n M Z
  have hT6 : 0 ≤ D*(1+T)^(-(1:ℝ)/6) := mul_nonneg hD (Real.rpow_nonneg (by linarith) _)
  have hrel : (j:ℝ)*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 ≤
      D*(1+T)^(-(1:ℝ)/6)/cl*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hcl]
    have := mul_le_mul_of_nonneg_left hlo hT6
    nlinarith
  have := le_abs_self (inner ℝ Z (cSum ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203
    (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z)-inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))
  have e : (1+D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)=
      inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+D*(1+T)^(-(1:ℝ)/6)/cl*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    ring
  rw [e]
  linarith

/-- **le:gr-loc, fourth line, in the form used for the insertion work**:
`b_0⟨Z,Y⟩≤-(1-D(1+T)^{-1/6}/c)b_0⟨Z,Λ_{[j]}Z⟩+b_0‖Z‖‖Y-(D_T)_{[j]}Z‖` (in use `Y=𝒫_jZ`). -/
theorem ins_form {ν : ℝ} (hν : 0<ν) :
    ∃ D cl : ℝ,0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T → ∀ {b0 : ℝ},0 ≤ b0 →
      ∀ {j : ℕ} (Z Y : Ten (SlabCoord (Site n M)) j),
      b0*inner ℝ Z Y ≤ -(1-D*(1+T)^(-(1:ℝ)/6)/cl)*(b0*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))+
        b0*(‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖) := by
  obtain ⟨D,hD,h4⟩ := gr_loc_fourth hν
  obtain ⟨cl,hcl,hl⟩ := lam_lower hν
  refine ⟨D,cl,hD,hcl,fun n M _ T hT b0 hb j Z Y => ?_⟩
  have h := h4 n M hT Z Y
  have hlo := hl n M Z
  have hT6 : 0 ≤ D*(1+T)^(-(1:ℝ)/6) := mul_nonneg hD (Real.rpow_nonneg (by linarith) _)
  have hrel : (j:ℝ)*(D*(1+T)^(-(1:ℝ)/6))*‖Z‖^2 ≤
      D*(1+T)^(-(1:ℝ)/6)/cl*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hcl]
    have := mul_le_mul_of_nonneg_left hlo hT6
    nlinarith
  have := le_abs_self (inner ℝ Z Y+inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))
  have h5 : inner ℝ Z Y ≤ -(1-D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+
      ‖Z‖*‖Y-cSum (DT (n:=n) (M:=M) ν T) Z‖ := by
    have e : -(1-D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)=
        -inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+D*(1+T)^(-(1:ℝ)/6)/cl*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
      ring
    rw [e]; linarith
  have := mul_le_mul_of_nonneg_left h5 hb
  linarith

end SlabHeat3D
