import SlabHeat3D.M4RecNorm

/-!
# M4: le:gr-coarse with the level-zero source read as a rise

`rec_slab_coarse` bounds `Z_{0,0}` by `R X_χ‖S_0‖`, the time integral of its forcing. For the test,
`S_0=nε\mathsf R_2G` is itself a rise, and the time-square estimate of the three new legs
(`slab_duh_rise` with `d=1`) gives `‖Z_{0,0}(r)‖\le|nε|\sqrt{4n^{-1}\mathrm{riseQ}\,r}\,X_χ‖G‖
=\sqrt{4b_0\mathrm{riseQ}\,r}\,X_χ‖G‖` (`rec00_rise`), of the same form as the rise cost `riseK`, without
the factor `\sqrt n` of `nε`. `rec_slab_coarse0` is `rec_slab_coarse` with any level-zero bound `X_0`.
This is (gr-coarse-in) for `‖F‖\le1`: "Each `Z_{i,l}` and each `Z_i` satisfies (gr-coarse-in)".
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix
open scoped InnerProductSpace

section slab
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

theorem rec_slab_coarse0 (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ)
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {X0 : ℝ} (hX0 : 0 ≤ X0) (h00 : ∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) :
    ∀ i l,∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      coarseB (riseK n ν ε C R) (b0*p*R) X0 i l := by
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  set B := coarseB (riseK n ν ε C R) (b0*p*R) X0
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hQ : 0 ≤ riseQ ν C := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    unfold riseQ; have := physRowConst_nonneg ν; positivity
  have cZ : ∀ i l,Continuous (Z i l) := fun i l => rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i l
  have dec : ∀ {r},r ∈ Set.Icc 0 R → ∀ u ∈ Set.Icc (0:ℝ) (n*r),
      positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) := fun hr u hu =>
    decay u ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left hr.2 hnr.le)⟩
  have hdis : ∀ i,∀ v : Ten (SlabCoord (Site n M)) (2*i+4),
      ⟪levGen hν hε hs (2*i+4) (n:ℝ) (sc i) v,v⟫_ℝ ≤ 0 := by
    intro i v
    have := levGen_dis hν hε hs hn (2*i+4) (Nat.cast_nonneg n) (sc i) v
    rw [real_inner_comm]
    exact this.trans (by nlinarith [sq_nonneg ‖v‖,hs0 i])
  have hXn : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hR⟩)
  have h0 : ∀ i l,0 ≤ B i l := coarseB_nonneg (fun i => by unfold riseK; positivity) (by positivity) hX0
  have sq_step : ∀ {c D : ℝ},0 ≤ c → 0 ≤ D → Real.sqrt (c*(R*D^2))=Real.sqrt (c*R)*D := by
    intro c D hc hD
    rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq hD]
  intro i; induction i with
  | zero =>
    intro l; induction l with
    | zero =>
      intro r hr
      simpa only [B,coarseB] using h00 r hr
    | succ l ih =>
      intro r hr
      have h1 := (recZ_first_le (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4)) (src:=fun r => χ r • S0)
        (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc i • 1) (fun i => grP U H a τ z (2*i+4))
        (fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) b0 (hχ.smul continuous_const)
        (fun v => by unfold levGen at hdis; exact hdis 0 v) (hP 0) hb0 hr.1).2 l
      refine h1.trans ?_
      have := int_le_const (cZ 0 l).norm hr.1 hr.2 (h0 0 l) fun u hu => ih u ⟨hu.1,hu.2.trans hr.2⟩
      calc b0*p*∫ u in (0)..r,‖Z 0 l u‖ ≤ b0*p*(R*B 0 l) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by simp only [B,coarseB]; ring
  | succ i ihi =>
    intro l; induction l with
    | zero =>
      intro r hr
      have h1 := rec_slab_rise_zero hν hε hs hn b0 H sc a τ z hχ S0 i (hs0 (i+1)) hc hr.1 (dec hr)
      have h2 := int_le_const ((cZ i 0).norm.pow 2) hr.1 hr.2 (sq_nonneg (B i 0))
        fun u hu => pow_le_pow_left₀ (norm_nonneg _) (ihi 0 u ⟨hu.1,hu.2.trans hr.2⟩) 2
      have hc0 : 0 ≤ (((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C := by positivity
      have h3 : ‖Z (i+1) 0 r‖^2 ≤ ((n:ℝ)*ε)^2*((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*(R*B i 0^2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : ‖Z (i+1) 0 r‖ ≤ Real.sqrt (((n:ℝ)*ε)^2*((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*(R*B i 0^2)) := by
        rw [← Real.sqrt_sq (norm_nonneg (Z (i+1) 0 r))]; exact Real.sqrt_le_sqrt h3
      refine h4.trans (le_of_eq ?_)
      rw [mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,sq_step hc0 (h0 i 0)]
      simp only [B,coarseB,riseK]; ring
    | succ l ihl =>
      intro r hr
      have h1 := rec_slab_succ_le hν hε hs hn b0 H sc a τ z hχ S0 i l (hs0 (i+1)) hc hr.1 hb0 (hP (i+1)) (dec hr)
      have h2 := int_le_const ((cZ i (l+1)).norm.pow 2) hr.1 hr.2 (sq_nonneg (B i (l+1)))
        fun u hu => pow_le_pow_left₀ (norm_nonneg _) (ihi (l+1) u ⟨hu.1,hu.2.trans hr.2⟩) 2
      have h3 := int_le_const (cZ (i+1) l).norm hr.1 hr.2 (h0 (i+1) l) fun u hu => ihl u ⟨hu.1,hu.2.trans hr.2⟩
      have hc0 : 0 ≤ (((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C := by positivity
      refine h1.trans ?_
      have e1 : Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*∫ u in (0)..r,‖Z i (l+1) u‖^2) ≤
          Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*R)*B i (l+1) := by
        rw [← sq_step hc0 (h0 i (l+1))]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hc0)
      calc _ ≤ abs ((n:ℝ)*ε)*(Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*R)*B i (l+1))+
            b0*p*(R*B (i+1) l) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by simp only [B,coarseB,riseK]; ring

/-- The level-zero bound of the test: `S_0=nε\mathsf R_2G` is a rise. -/
noncomputable def x00 (n : ℕ) (ν ε C R Xχ Gn : ℝ) : ℝ :=
  abs ((n:ℝ)*ε)*Real.sqrt (((((1:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*R)*(Xχ*Gn)

/-- **The level-zero tensor of the test is a rise.** -/
theorem rec00_rise (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (G : Ten (SlabCoord (Site n M)) 2)
    {C R Xχ : ℝ} (hs0 : 0 ≤ sc 0) (hc : 0<C) (hR : 0 ≤ R) (hX : ∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) :
    ∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) 0 0 r‖ ≤
      x00 n ν ε C R Xχ ‖G‖ := by
  intro r hr
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have e : recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) 0 0 r=((n:ℝ)*ε) •
      duh ((n:ℝ) • cSum (j:=1+3) (energyDriftMatrix U)ᵀ-sc 0 • 1) (fun u => riseL U⁻¹ 1 (χ u • G)) r := by
    rw [← duh_smul]
    show duh _ (fun u => χ u • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G)) r=_
    congr 1; funext u
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_comm (χ u)]
  have dec : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) := fun u hu =>
    decay u ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left hr.2 hnr.le)⟩
  have h1 := slab_duh_rise hν hε hs hn 1 hs0 hc hr.1 dec (g:=fun u => χ u • G) (hχ.smul continuous_const)
  have hXn : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hR⟩)
  have h2 : ∫ u in (0)..r,‖χ u • G‖^2 ≤ R*(Xχ*‖G‖)^2 :=
    int_le_const ((hχ.smul continuous_const).norm.pow 2) hr.1 hr.2 (sq_nonneg _) fun u hu => by
      rw [norm_smul,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hX u ⟨hu.1,hu.2.trans hr.2⟩) (norm_nonneg _)) 2
  have hQ : 0 ≤ riseQ ν C := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    unfold riseQ; have := physRowConst_nonneg ν; positivity
  have hc0 : 0 ≤ (((1:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C := by positivity
  rw [e,norm_smul,Real.norm_eq_abs]
  unfold x00
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg (duh _ _ r)),← Real.sqrt_sq (by positivity : 0 ≤ Xχ*‖G‖),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (h1.trans ?_)
  have := mul_le_mul_of_nonneg_left h2 hc0
  push_cast at this ⊢
  nlinarith [this]

end slab
end SlabHeat3D
