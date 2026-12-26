import SlabHeat3D.M4RecF0
import SlabHeat3D.M4RecBounded
import SlabHeat3D.M4RecSmall

/-!
# M4: the coarse inputs of the recursion up to the last level

growing.tex uses le:gr-coarse only for `i\le m`, and `gr_P_cost` bounds `‖𝒫_{2i+4}‖` only with a
factor growing in `i`. The bounds of `M4RecF0` and `rec_small_r` with `‖𝒫_{2i+4}‖\le p` asked only for
`i\le m` and concluded for `i\le m` (`rec_slab_coarse0_le`, `rec_slab_F0_le`, `rec_slab_Zd0_le`,
`rec_slab_Cd0_le`, `rec_small_r_le`); the generator bound at one level asks the insertion bound only
there (`rec_slab_C_le_at`).
-/

namespace SlabHeat3D
open FiniteMin Matrix Tensor

section slab
variable {n M : ℕ} [NeZero M]
variable (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (s : ℕ → ℝ) {ι : Type*} [Fintype ι]
    (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (S0 : Ten (SlabCoord (Site n M)) 4)

/-- `rec_slab_C_le` with the insertion bound at the level `i` only. -/
theorem rec_slab_C_le_at {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    {r Xχ p : ℝ} (hX : |χ r| ≤ Xχ) (hb0 : 0 ≤ b0)
    (i l : ℕ) (hP : ∀ v : Ten (SlabCoord (Site n M)) (2*i+4),‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    {ρ : ℕ → ℝ} (hR : ∀ i (x : Ten (SlabCoord (Site n M)) (2*i+3+1)),‖riseL Ainv (2*i+3) x‖ ≤ ρ i*‖x‖)
    {B B' : ℕ → ℕ → ℝ} (hB : ∀ i l,‖recSlab U Ainv ε b0 H s a τ z χ S0 i l r‖ ≤ B i l)
    (hB' : ∀ i l,‖recSlab U Ainv ε b0 H s a τ z χ' S0 i l r‖ ≤ B' i l) (hρ : ∀ i,0 ≤ ρ i) (hp : 0 ≤ p) :
    (n:ℝ)*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U Ainv ε b0 H s a τ z χ S0 i l r)‖ ≤
      B' i l+abs (s i)*B i l+(if i=0 then (if l=0 then Xχ*‖S0‖ else 0) else abs ((n:ℝ)*ε)*(ρ (i-1)*B (i-1) l))+
        (if l=0 then 0 else b0*(p*B i (l-1))) := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  set Z := recSlab U Ainv ε b0 H s a τ z χ S0
  set Z' := recSlab U Ainv ε b0 H s a τ z χ' S0
  set C := fun k => cSum (j:=2*k+4) (energyDriftMatrix U)ᵀ
  have nn : (n:ℝ)*‖C i (Z i l r)‖=‖(n:ℝ) • C i (Z i l r)‖ := by
    rw [norm_smul,Real.norm_natCast]
  have gen : ∀ w : Ten (SlabCoord (Site n M)) (2*i+4),Z' i l r=(n:ℝ) • C i (Z i l r)-s i • Z i l r+w →
      ‖(n:ℝ) • C i (Z i l r)‖ ≤ B' i l+abs (s i)*B i l+‖w‖ := by
    intro w e
    have : (n:ℝ) • C i (Z i l r)=Z' i l r+s i • Z i l r-w := by rw [e]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hB' i l) ?_)) le_rfl)
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB i l) (abs_nonneg _)
  rw [nn]
  cases i with
  | zero =>
    have h := rec_slab_first U Ainv ε b0 H s a τ z S0 hχc r
    cases l with
    | zero =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 0 0 r).unique h.1
      have hw : ‖χ r • S0‖ ≤ Xχ*‖S0‖ := by
        rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
      have := gen _ e
      simp only [if_true,add_zero]
      linarith
    | succ l =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 0 (l+1) r).unique (h.2 l)
      have hw : ‖b0 • grP U H a τ z 4 (Z 0 l r)‖ ≤ b0*(p*B 0 l) := by
        rw [norm_smul,Real.norm_of_nonneg hb0]
        exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left (hB 0 l) hp)) hb0
      have := gen _ e
      simp only [if_true,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      linarith
  | succ i =>
    have h := rec_slab_next U Ainv ε b0 H s a τ z S0 hχc i r
    have hr : ∀ l,‖((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i l r)‖ ≤ abs ((n:ℝ)*ε)*(ρ i*B i l) := fun l => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hR i _).trans (mul_le_mul_of_nonneg_left (hB i l) (hρ i))) (abs_nonneg _)
    cases l with
    | zero =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 (i+1) 0 r).unique h.1
      have := gen _ e
      have hw := hr 0
      simp only [Nat.add_one_ne_zero,if_false,if_true,add_zero,Nat.add_sub_cancel]
      linarith
    | succ l =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 (i+1) (l+1) r).unique (h.2 l)
      have e' : Z' (i+1) (l+1) r=(n:ℝ) • C (i+1) (Z (i+1) (l+1) r)-s (i+1) • Z (i+1) (l+1) r+
          (((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i (l+1) r)+b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l r)) :=
        e.trans (by abel)
      have := gen _ e'
      have hw : ‖((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i (l+1) r)+b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l r)‖ ≤
          abs ((n:ℝ)*ε)*(ρ i*B i (l+1))+b0*(p*B (i+1) l) := by
        refine (norm_add_le _ _).trans (add_le_add (hr (l+1)) ?_)
        rw [norm_smul,Real.norm_of_nonneg hb0]
        exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left (hB (i+1) l) hp)) hb0
      simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      linarith

end slab

open Finset Set
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "J" => SlabCoord (Site n M)

theorem rec_slab_coarse0_le (m : ℕ) (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {X0 : ℝ} (hX0 : 0 ≤ X0) (h00 : ∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) :
    ∀ i ≤ m,∀ l,∀ r ∈ Set.Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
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
    intro him l; induction l with
    | zero =>
      intro r hr
      simpa only [B,coarseB] using h00 r hr
    | succ l ih =>
      intro r hr
      have h1 := (recZ_first_le (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4)) (src:=fun r => χ r • S0)
        (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-sc i • 1) (fun i => grP U H a τ z (2*i+4))
        (fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) b0 (hχ.smul continuous_const)
        (fun v => by unfold levGen at hdis; exact hdis 0 v) (hP 0 him) hb0 hr.1).2 l
      refine h1.trans ?_
      have := int_le_const (cZ 0 l).norm hr.1 hr.2 (h0 0 l) fun u hu => ih u ⟨hu.1,hu.2.trans hr.2⟩
      calc b0*p*∫ u in (0)..r,‖Z 0 l u‖ ≤ b0*p*(R*B 0 l) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by simp only [B,coarseB]; ring
  | succ i ihi =>
    intro him l
    have hi' : i ≤ m := by omega
    induction l with
    | zero =>
      intro r hr
      have h1 := rec_slab_rise_zero hν hε hs hn b0 H sc a τ z hχ S0 i (hs0 (i+1)) hc hr.1 (dec hr)
      have h2 := int_le_const ((cZ i 0).norm.pow 2) hr.1 hr.2 (sq_nonneg (B i 0))
        fun u hu => pow_le_pow_left₀ (norm_nonneg _) (ihi hi' 0 u ⟨hu.1,hu.2.trans hr.2⟩) 2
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
      have h1 := rec_slab_succ_le hν hε hs hn b0 H sc a τ z hχ S0 i l (hs0 (i+1)) hc hr.1 hb0 (hP (i+1) him) (dec hr)
      have h2 := int_le_const ((cZ i (l+1)).norm.pow 2) hr.1 hr.2 (sq_nonneg (B i (l+1)))
        fun u hu => pow_le_pow_left₀ (norm_nonneg _) (ihi hi' (l+1) u ⟨hu.1,hu.2.trans hr.2⟩) 2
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

theorem rec_slab_F0_le (m : ℕ) (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (h00 : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') :
    ∀ i ≤ m,∀ l,∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) X0)
        (coarseB (riseK n ν ε C R) (b0*p*R) X0') sc b0 p Xχ ‖S0‖ i l := by
  intro i hi l r hr
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  have hB := rec_slab_coarse0_le hν hε hs m hn b0 H sc a τ z hχc S0 hs0 hc hR hb0 hp hX hP decay hX0 h00
  have hB' := rec_slab_coarse0_le hν hε hs m hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay hX0' h00'
  set Bt : ℕ → ℕ → ℝ := fun i' l' => if i' ≤ m then coarseB (riseK n ν ε C R) (b0*p*R) X0 i' l' else
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' r‖ with hBtd
  set Bt' : ℕ → ℕ → ℝ := fun i' l' => if i' ≤ m then coarseB (riseK n ν ε C R) (b0*p*R) X0' i' l' else
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 i' l' r‖ with hBt'd
  have hBt : ∀ i' l',‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' r‖ ≤ Bt i' l' := fun i' l' => by
    simp only [Bt]; split_ifs with h
    · exact hB i' h l' r hr
    · exact le_rfl
  have hBt' : ∀ i' l',‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 i' l' r‖ ≤ Bt' i' l' := fun i' l' => by
    simp only [Bt']; split_ifs with h
    · exact hB' i' h l' r hr
    · exact le_rfl
  have hCl := rec_slab_C_le_at U U⁻¹ ε b0 H sc a τ z S0 hχ hχ' h0 (hX r hr) hb0 i l (hP i hi)
    (ρ:=fun i => raiseCost ν (2*i+3)) (fun i x => riseL_le hν hε hs (2*i+3) x) hBt hBt'
    (fun i => Real.sqrt_nonneg _) hp
  have r1 : Bt i l=coarseB (riseK n ν ε C R) (b0*p*R) X0 i l := if_pos hi
  have r2 : Bt' i l=coarseB (riseK n ν ε C R) (b0*p*R) X0' i l := if_pos hi
  have r3 : Bt (i-1) l=coarseB (riseK n ν ε C R) (b0*p*R) X0 (i-1) l := if_pos (by omega)
  have r4 : Bt i (l-1)=coarseB (riseK n ν ε C R) (b0*p*R) X0 i (l-1) := if_pos hi
  rw [r1,r2,r3,r4] at hCl
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have e : Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖=
      (n:ℝ)*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖/Real.sqrt n := by
    rw [eq_div_iff hsn.ne',mul_comm (Real.sqrt n),mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
  rw [e]
  unfold recF
  have h2 := div_le_div_of_nonneg_right hCl hsn.le
  have h1 := hB i hi l r hr
  have : (i-1)*2+3=2*(i-1)+3 := by ring
  simp only [this] at h2
  linarith

theorem rec_slab_Zd0_le (m : ℕ) (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') (i : ℕ) (hi : i ≤ m) (l : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    ∀ u ∈ Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*coarseB (riseK n ν ε C R) (b0*p*R) X0' i l := by
  intro u hu
  have hB' := rec_slab_coarse0_le hν hε hs m hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay hX0' h00' i hi l
  have hd := fun x => rec_slab_deriv U U⁻¹ ε b0 H sc a τ z S0 hχ hχ' h0 i l x
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f:=recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l)
    (f':=fun x => recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 i l x) (C:=coarseB (riseK n ν ε C R) (b0*p*R) X0' i l)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hB' x ⟨hu.1.trans hx.1,hx.2.le.trans hr.2⟩) r ⟨hu.2,le_rfl⟩
  rw [norm_sub_rev] at this; linarith

theorem rec_slab_Cd0_le (m : ℕ) (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (h00 : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') (i : ℕ) (hi : i ≤ m) (l : ℕ) :
    ∀ u ∈ Icc 0 R,‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) X0)
        (coarseB (riseK n ν ε C R) (b0*p*R) X0') sc b0 p Xχ ‖S0‖ i l/Real.sqrt n := by
  intro u hu
  have h := rec_slab_F0_le hν hε hs m hn b0 H sc a τ z hχ hχ' h0 S0 hs0 hc hR hb0 hp hX hX' hP decay hX0 h00 hX0' h00' i hi l u hu
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [le_div_iff₀ hsn]
  nlinarith [norm_nonneg (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)]

theorem rec_small_r_le (m : ℕ) (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4)
    {C B p Xχ K : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hB : 0 ≤ B) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hK : 0 ≤ K)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (i l : ℕ) (hi : i ≤ m)
    (hKi : ∀ i' < i,riseK n ν ε C B i' ≤ K) {r : ℝ} (hr : r ∈ Icc 0 B) :
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤ r*(2^(i+l)*K^i*(b0*p*B)^l*(Xχ*‖S0‖)) := by
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h := rec_slab_coarse_le hν hε hs m hn b0 H sc a τ z hχ S0 hs0 hc hr.1 hb0 hp
    (fun u hu => hX u ⟨hu.1,hu.2.trans hr.2⟩) hP
    (fun u hu => decay u ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left hr.2 hn')⟩) i hi l r ⟨hr.1,le_rfl⟩
  have h2 := coarseB_le (k:=riseK n ν ε C r) (q:=b0*p*r) (X:=r*(Xχ*‖S0‖)) (K:=K)
    (by have := hr.1; positivity) (by have := hr.1; positivity) hK i l
    (fun i' hi' => ⟨riseK_nonneg _ _ _ _ _ _,(riseK_mono n ν ε hc hr.2 i').trans (hKi i' hi')⟩)
  have hq : (b0*p*r)^l ≤ (b0*p*B)^l :=
    pow_le_pow_left₀ (by have := hr.1; positivity) (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hb0 hp)) l
  have h3 : 2^(i+l)*K^i*(b0*p*r)^l*(r*(Xχ*‖S0‖)) ≤ 2^(i+l)*K^i*(b0*p*B)^l*(r*(Xχ*‖S0‖)) := by
    have : 0 ≤ r*(Xχ*‖S0‖) := by have := hr.1; positivity
    gcongr
  calc _ ≤ _ := h
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := by ring

end
end SlabHeat3D
