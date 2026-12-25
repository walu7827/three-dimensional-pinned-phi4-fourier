import SlabHeat3D.M4SwitchNegl
import SlabHeat3D.M4CoarseCount
import SlabHeat3D.M4RecInputs

/-!
# M4: the recursion is small at small times, and the head of the return window

With zero initial data the recursion starts linearly: on `[0,B]`,
`‖Z_{i,l}(r)‖\le r·2^{i+l}K^i(b_0pB)^lX_χ‖S_0‖` (`rec_small_r`, from `rec_slab_coarse` on `[0,r]`
and `coarseB_le`, the rise costs `riseK` being increasing in the length, `riseK_mono`). This pays the
head of the return window in `desc_rec_all_S`: for `nr<T'` only `[nr,T']` is missing, and
`|b_0|‖(∫_{nr}^{T'}G_{S_l})Z(r)‖\le|b_0|(T'^2/n)·6jσ^{j-1}C_0K_Z` uniformly in `r` (`window_head_le`):
pr:dir-energy, "with zero initial data on the first short interval".
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem riseK_mono (n : ℕ) (ν ε : ℝ) {C R R' : ℝ} (hc : 0<C) (hR : R ≤ R') (i : ℕ) :
    riseK n ν ε C R i ≤ riseK n ν ε C R' i := by
  unfold riseK
  have hQ : 0 ≤ riseQ ν C := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    unfold riseQ; have := physRowConst_nonneg ν; positivity
  have h0 : 0 ≤ (((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C := by positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR h0)) (abs_nonneg _)

theorem riseK_nonneg (n : ℕ) (ν ε C R : ℝ) (i : ℕ) : 0 ≤ riseK n ν ε C R i := by
  unfold riseK; positivity

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "J" => SlabCoord (Site n M)

/-- **The recursion starts linearly.** -/
theorem rec_small_r (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4)
    {C B p Xχ K : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hB : 0 ≤ B) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hK : 0 ≤ K)
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (i l : ℕ)
    (hKi : ∀ i' < i,riseK n ν ε C B i' ≤ K) {r : ℝ} (hr : r ∈ Icc 0 B) :
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤ r*(2^(i+l)*K^i*(b0*p*B)^l*(Xχ*‖S0‖)) := by
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h := rec_slab_coarse hν hε hs hn b0 H sc a τ z hχ S0 hs0 hc hr.1 hb0 hp
    (fun u hu => hX u ⟨hu.1,hu.2.trans hr.2⟩) hP
    (fun u hu => decay u ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left hr.2 hn')⟩) i l r ⟨hr.1,le_rfl⟩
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

/-- **The head of the return window**, uniformly in `r`. -/
theorem window_head_le (i : ℕ) {Sl : Matrix J J ℝ} {σ C0 T Kz b0 r : ℝ} (hσ : 0 ≤ σ) (hSl : ‖Sl‖ ≤ σ)
    (hT : 0 ≤ T) (hr : 0 ≤ r) (hn : 0<n)
    (hC0 : ∀ t ∈ Icc 0 T,‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (energyDriftMatrix U)ᵀ t) x y :
      Matrix J J ℝ)‖ ≤ C0)
    (W : Ten J (2*i+4)) (hKz0 : 0 ≤ Kz) (hW : ‖W‖ ≤ r*Kz) :
    |b0| *‖(∫ t in (min T (n*r))..T,retG Sl (energyDriftMatrix U)ᵀ U i t) W‖ ≤
      |b0| *(T^2/n)*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*C0)))*Kz := by
  have hu : (U)ᵀ=U := energy_root_symm hν hε hs
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hC00 : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0 ⟨le_rfl,hT⟩)
  set G := 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*C0))
  have hG : 0 ≤ G := by positivity
  have hKz : 0 ≤ r*Kz := (norm_nonneg _).trans hW
  rcases le_or_gt T (n*r) with h|h
  · rw [min_eq_left h,intervalIntegral.integral_same,ContinuousLinearMap.zero_apply,norm_zero,mul_zero]
    positivity
  · rw [min_eq_right h.le]
    have hb : ∀ t ∈ Set.uIoc (n*r) T,‖retG Sl (energyDriftMatrix U)ᵀ U i t‖ ≤ G := fun t ht => by
      rw [Set.uIoc_of_le h.le] at ht
      have ht0 : 0 ≤ t := (mul_nonneg hn'.le hr).trans ht.1.le
      unfold retG
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      have h1 := retS_norm (j:=2*i+4) hu (Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (energyDriftMatrix U)ᵀ t) x y) Sl hσ hSl ht0
      have h2 := hC0 t ⟨ht0,ht.2⟩
      have h3 : (2*i+4:ℕ)*(σ^(2*i+4-1)*‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (energyDriftMatrix U)ᵀ t) x y :
          Matrix J J ℝ)‖) ≤ (2*i+4:ℕ)*(σ^(2*i+4-1)*C0) := by
        have : 0 ≤ σ^(2*i+4-1) := pow_nonneg hσ _
        gcongr
      simp only [G]; linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (by linarith)] at hI
    have h4 := (ContinuousLinearMap.le_opNorm _ W).trans (mul_le_mul hI hW (norm_nonneg _) (mul_nonneg hG (by linarith)))
    have hrT : r ≤ T/n := by rw [le_div_iff₀ hn']; linarith
    have h5 : G*(T-n*r)*(r*Kz) ≤ T^2/n*G*Kz := by
      have a1 : T-n*r ≤ T := by nlinarith
      have a2 : r*Kz ≤ T/n*Kz := mul_le_mul_of_nonneg_right hrT hKz0
      calc G*(T-n*r)*(r*Kz) ≤ G*T*(T/n*Kz) := by
            have : 0 ≤ T-n*r := by linarith
            gcongr
        _ = T^2/n*G*Kz := by ring
    have := mul_le_mul_of_nonneg_left (h4.trans h5) (abs_nonneg b0)
    linarith

end
end SlabHeat3D
