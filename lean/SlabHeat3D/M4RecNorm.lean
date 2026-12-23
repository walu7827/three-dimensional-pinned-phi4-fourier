import SlabHeat3D.M4RiseAdj
import SlabHeat3D.M4Energy
import SlabHeat3D.M4GrPComm

/-!
# M4: norms of the test tensors along the recursion (le:gr-coarse)

growing.tex, le:gr-coarse: "Each `Z_{i,l}` and each `Z_i` satisfies
(gr-coarse-in)". The propagation `e^{t(n𝖢_j-s)}` is a contraction
(`levGen_dis`), so a Duhamel term is at most the time integral of its forcing
(`duh_norm_le`); an insertion costs `b_0‖𝒫‖` per unit time
(`recZ_succ_succ_le`, `recZ_first_le`), and a rise is read by its three new legs
(`rec_slab_rise_zero`, `slab_duh_rise`).
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set
open scoped InnerProductSpace

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A dissipative generator gives a contraction, `‖e^{tB}v‖≤‖v‖` for `t≥0`. -/
theorem exp_contr (B : V →L[ℝ] V) (hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • B) v‖ ≤ ‖v‖ := by
  have h := exp_energy_bound B 1 (fun v w => by simp) (m₁:=1) (m₂:=1) (κ:=0)
    (fun v => by simp) (fun v => by simp)
    (fun v => by simpa [real_inner_comm] using hB v) v ht
  simp only [one_mul,mul_zero,zero_mul,Real.exp_zero] at h
  exact abs_le_of_sq_le_sq' h (norm_nonneg _) |>.2

/-- **A Duhamel term is at most the integral of its forcing**, for a dissipative generator. -/
theorem duh_norm_le (B : V →L[ℝ] V) (hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0) {f : ℝ → V} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ‖duh B f r‖ ≤ ∫ u in (0)..r,‖f u‖ := by
  rw [duh_eq B hf r]
  have cf : Continuous fun u => NormedSpace.exp ((r-u) • B) (f u) :=
    ((exp_cont B).comp (continuous_const.sub continuous_id)).clm_apply hf
  refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
  exact integral_mono_on hr (cf.norm.intervalIntegrable _ _) (hf.norm.intervalIntegrable _ _)
    fun u hu => exp_contr B hB _ (by linarith [hu.2])
end

section rec
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0}

/-- **Insertions at a higher level**: `‖Z_{i+1,l+1}(r)‖≤‖∫e^{(r-u)A}R_iZ_{i,l+1}‖+b_0p∫_0^r‖Z_{i+1,l}‖`. -/
theorem recZ_succ_succ_le (hs : Continuous src) (i l : ℕ) (hdis : ∀ v,⟪A (i+1) v,v⟫_ℝ ≤ 0) {p : ℝ}
    (hP : ∀ v,‖Pc (i+1) v‖ ≤ p*‖v‖) (hb0 : 0 ≤ b0) {r : ℝ} (hr : 0 ≤ r) :
    ‖recZ A Pc Rs b0 src (i+1) (l+1) r‖ ≤ ‖duh (A (i+1)) (fun u => Rs i (recZ A Pc Rs b0 src i (l+1) u)) r‖+
      b0*p*∫ u in (0)..r,‖recZ A Pc Rs b0 src (i+1) l u‖ := by
  have cZ := recZ_cont A Pc Rs b0 hs (i+1) l
  have cf : Continuous fun u => b0 • Pc (i+1) (recZ A Pc Rs b0 src (i+1) l u) :=
    ((Pc (i+1)).continuous.comp cZ).const_smul b0
  rw [recZ_succ_succ A Pc Rs b0 hs i l r]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (duh_norm_le _ hdis cf hr).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on hr (cf.norm.intervalIntegrable _ _) ((continuous_const.mul cZ.norm).intervalIntegrable _ _)
    fun u _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb0,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP _) hb0

/-- **The first level**: `‖Z_{0,0}(r)‖≤∫_0^r‖src‖`, `‖Z_{0,l+1}(r)‖≤b_0p∫_0^r‖Z_{0,l}‖`. -/
theorem recZ_first_le (hs : Continuous src) (hdis : ∀ v,⟪A 0 v,v⟫_ℝ ≤ 0) {p : ℝ}
    (hP : ∀ v,‖Pc 0 v‖ ≤ p*‖v‖) (hb0 : 0 ≤ b0) {r : ℝ} (hr : 0 ≤ r) :
    ‖recZ A Pc Rs b0 src 0 0 r‖ ≤ ∫ u in (0)..r,‖src u‖ ∧
    ∀ l,‖recZ A Pc Rs b0 src 0 (l+1) r‖ ≤ b0*p*∫ u in (0)..r,‖recZ A Pc Rs b0 src 0 l u‖ := by
  refine ⟨duh_norm_le _ hdis hs hr,fun l => ?_⟩
  have cZ := recZ_cont A Pc Rs b0 hs 0 l
  have cf : Continuous fun u => b0 • Pc 0 (recZ A Pc Rs b0 src 0 l u) :=
    ((Pc 0).continuous.comp cZ).const_smul b0
  have e : recZ A Pc Rs b0 src 0 (l+1) r=duh (A 0) (fun u => b0 • Pc 0 (recZ A Pc Rs b0 src 0 l u)) r := by
    show duh (A 0) (fun r => (if l+1=0 then src else 0) r+b0 • Pc 0 (recZ A Pc Rs b0 src 0 l r)) r=_
    simp
  rw [e]
  refine (duh_norm_le _ hdis cf hr).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on hr (cf.norm.intervalIntegrable _ _) ((continuous_const.mul cZ.norm).intervalIntegrable _ _)
    fun u _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb0,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP _) hb0
end rec

end SlabHeat3D.FiniteMin

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix
open scoped InnerProductSpace

section slab
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- **le:gr-coarse, the step at a higher level on the slab**: with `‖𝒫_jv‖≤p‖v‖`,
`‖Z_{i+1,l+1}(r)‖≤nε((2i+4)²n^{-1}Q∫_0^r‖Z_{i,l+1}‖²)^{1/2}+b_0p∫_0^r‖Z_{i+1,l}‖`. -/
theorem rec_slab_succ_le (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (i l : ℕ)
    {C r p : ℝ} (hs0 : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r) (hb0 : 0 ≤ b0)
    (hP : ∀ v,‖grP U H a τ z (2*(i+1)+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) :
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) (l+1) r‖ ≤
      abs ((n:ℝ)*ε)*Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*
        ∫ u in (0)..r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i (l+1) u‖^2)+
      b0*p*∫ u in (0)..r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l u‖ := by
  have hdis : ∀ v : Ten (SlabCoord (Site n M)) (2*(i+1)+4),
      ⟪levGen hν hε hs (2*(i+1)+4) (n:ℝ) (sc (i+1)) v,v⟫_ℝ ≤ 0 := by
    intro v
    have := levGen_dis hν hε hs hn (2*(i+1)+4) (Nat.cast_nonneg n) (sc (i+1)) v
    rw [real_inner_comm]
    exact this.trans (by nlinarith [sq_nonneg ‖v‖,hs0])
  have h := recZ_succ_succ_le (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4))
    (src:=fun r => χ r • S0) (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc i • 1)
    (fun i => grP U H a τ z (2*i+4)) (fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) b0
    (hχ.smul continuous_const) i l (fun v => by unfold levGen at hdis; exact hdis v) hP hb0 hr
  refine h.trans (add_le_add ?_ le_rfl)
  have e : duh ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc (i+1) • 1)
      (fun u => (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i (l+1) u)) r=
      ((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ-sc (i+1) • 1)
        (fun u => riseL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i (l+1) u)) r := by
    rw [← duh_smul]; rfl
  have e' : recZ (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4))
      (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc i • 1)
      (fun i => grP U H a τ z (2*i+4)) (fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) b0 (fun r => χ r • S0) i (l+1)=
      recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i (l+1) := rfl
  simp only [e'] at *
  rw [e,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (slab_duh_rise hν hε hs hn (2*i+3) hs0 hc hr decay
    (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i (l+1)))
end slab

end SlabHeat3D
