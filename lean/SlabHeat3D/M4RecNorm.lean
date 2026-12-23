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

/-- The coarse bound of the recursion: `B_{0,0}=X`, an insertion costs `q`, a rise `k_i`. -/
noncomputable def coarseB (k : ℕ → ℝ) (q X : ℝ) : ℕ → ℕ → ℝ
  | 0,0 => X
  | 0,l+1 => q*coarseB k q X 0 l
  | i+1,0 => k i*coarseB k q X i 0
  | i+1,l+1 => k i*coarseB k q X i (l+1)+q*coarseB k q X (i+1) l

/-- The rise cost `|nε|((2i+4)²n^{-1}QR)^{1/2}`. -/
noncomputable def riseK (n : ℕ) (ν ε C R : ℝ) (i : ℕ) : ℝ :=
  abs ((n:ℝ)*ε)*Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*R)

theorem coarseB_nonneg {k : ℕ → ℝ} {q X : ℝ} (hk : ∀ i,0 ≤ k i) (hq : 0 ≤ q) (hX : 0 ≤ X) :
    ∀ i l,0 ≤ coarseB k q X i l := by
  intro i; induction i with
  | zero => intro l; induction l with
    | zero => rw [coarseB]; exact hX
    | succ l ih => rw [coarseB]; exact mul_nonneg hq ih
  | succ i ihi => intro l; induction l with
    | zero => rw [coarseB]; exact mul_nonneg (hk i) (ihi 0)
    | succ l ihl => rw [coarseB]; exact add_nonneg (mul_nonneg (hk i) (ihi (l+1))) (mul_nonneg hq ihl)

theorem int_le_const {f : ℝ → ℝ} (hf : Continuous f) {r R B : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hB : 0 ≤ B)
    (h : ∀ u ∈ Set.Icc 0 r,f u ≤ B) : ∫ u in (0)..r,f u ≤ R*B := by
  have := intervalIntegral.integral_mono_on hr (hf.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    (continuous_const.intervalIntegrable (μ:=MeasureTheory.volume) _ _) h
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right hrR hB)

/-- **le:gr-coarse, the coarse bound of `‖Z_{i,l}‖`** on `[0,R]`: with `|χ|≤X_χ`, `‖𝒫_j‖≤p`,
`s_i≥0` and the decay of le:decay on `[0,nR]`, `‖Z_{i,l}(r)‖≤B_{i,l}` with
`B_{0,0}=RX_χ‖S_0‖`, insertion cost `b_0pR`, rise cost `riseK`. -/
theorem rec_slab_coarse (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ)
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) :
    ∀ i l,∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ*‖S0‖)) i l := by
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  set B := coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ*‖S0‖))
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
  have h0 : ∀ i l,0 ≤ B i l := coarseB_nonneg (fun i => by unfold riseK; positivity) (by positivity)
    (by positivity)
  have sq_step : ∀ {c D : ℝ},0 ≤ c → 0 ≤ D → Real.sqrt (c*(R*D^2))=Real.sqrt (c*R)*D := by
    intro c D hc hD
    rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq hD]
  intro i; induction i with
  | zero =>
    intro l; induction l with
    | zero =>
      intro r hr
      have h1 := (recZ_first_le (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4)) (src:=fun r => χ r • S0)
        (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc i • 1) (fun i => grP U H a τ z (2*i+4))
        (fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) b0 (hχ.smul continuous_const)
        (fun v => by unfold levGen at hdis; exact hdis 0 v) (hP 0) hb0 hr.1).1
      refine h1.trans ((int_le_const (B:=Xχ*‖S0‖) (hχ.smul continuous_const).norm hr.1 hr.2 (by positivity)
        fun u hu => ?_).trans (le_of_eq (by simp only [B,coarseB])))
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hX u ⟨hu.1,hu.2.trans hr.2⟩) (norm_nonneg _)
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
end slab

end SlabHeat3D
