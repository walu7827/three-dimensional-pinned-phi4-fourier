import SlabHeat3D.M4SelPair
import SlabHeat3D.M4SelOneOldSlab

/-!
# M4: two old legs read in the window rise, at a fixed time

growing.tex, proof of le:gr-identities (the window rise of the selected drift): with two old legs
read, the reading is that of the propagated previous tensor. At the time `τ` after the rise, the
propagation moves onto the two reading columns (`readML_exp_out`), the reading at old slots passes
through the insertion of the three new legs (`qReadM_insJ_dis`), which is bounded
(`insJ_norm_le`: one Bessel family and two bounded lengths), and the reading of `riseTen Y σ`
at two old slots is the reading of `Y` at the same slots (`riseTen_read_sq`):
`‖D_se^{τ𝖢}E_σriseTen Y‖≤√(P³)‖D_{s'}(e^{τC}c)Y‖` (`two_old_pt`), hence `≤√(P³)A·brk(n,0)`
under `TwoRd(Y,T,A)` (`two_old_rd`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- **The insertion of three legs is bounded**: `‖E_Jw‖²≤βL²∑_l‖w_l‖²`. -/
theorem insJ_norm_le {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (d : J) (e : Λ → J → ℝ) {β L : ℝ}
    (hβ : 0 ≤ β) (hb : ∀ u : J → ℝ,∑ l,(u ⬝ᵥ e l)^2 ≤ β*(u ⬝ᵥ u)) (hL : 0 ≤ L) (hl : ∀ l,e l ⬝ᵥ e l ≤ L)
    (w : Λ → Ten J j) :
    ‖insJ sJ d (fun _ => e) w‖^2 ≤ β*(L*L)*∑ l,‖w l‖^2 := by
  unfold insJ
  refine (synth_insert d e hβ hb (sJ 2) _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  refine (norm_insert_le d (e l) (sJ 1) _).trans ?_
  refine (mul_le_mul (hl l) (norm_insert_le d (e l) (sJ 0) _) (sq_nonneg _) hL).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl l) hL) (sq_nonneg _)

end SlabHeat3D.Tensor

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem epr_bessel (u : J → ℝ) :
    ∑ l,(u ⬝ᵥ energyPositionRow U⁻¹ l)^2 ≤ physRowConst ν*(u ⬝ᵥ u) := by
  have := site_row_bessel hν hε hs false u
  simpa only [position_site_row] using this

theorem epr_length (l : I) : energyPositionRow U⁻¹ l ⬝ᵥ energyPositionRow U⁻¹ l ≤ physRowConst ν := by
  rw [← position_site_row]; exact site_row_length hν hε hs false l

/-- **Two old legs read at the time `τ` after the rise.** -/
theorem two_old_pt (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (dd : J) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin 2 → I → J → ℝ) (Y : SlotArray J (d+1)) :
    ‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') c (NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd)))‖ ≤
      Real.sqrt (physRowConst ν^3)*‖readML (prevSlots s2') (prevSlots_inj s2' hs2') (fun k i => mflow (D) τ (c k i))
        (WithLp.toLp 2 Y : Ten J (d+1))‖ := by
  set s := oldSlots σ s2'
  have hs2 : Injective s := oldSlots_inj σ s2' hs2'
  have hu := root_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hexp := opNorm_exp_le hn hu (((univ : Finset (Fin (d+3))).erase (s 0)).erase (s 1)) hτ
  have e1 := readML_exp_out s hs2 c (D)ᵀ univ (mem_univ _) (mem_univ _) τ dd hexp
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd))
  refine le_trans (le_of_eq_of_le rfl e1) ?_
  have ec : (fun k i => (flowMat (D)ᵀ τ)ᵀ *ᵥ c k i)=fun k i => mflow (D) τ (c k i) :=
    funext fun k => funext fun i => flowMat_transpose_mulVec _ _ _
  rw [ec]
  set c' : Fin 2 → I → J → ℝ := fun k i => mflow (D) τ (c k i)
  have hP := physRowConst_nonneg ν
  have hdis : ∀ k,riseSlots σ k ∉ Set.range s := by
    rintro k ⟨k',hk'⟩; exact rest_ne_slots σ (s2' k') k hk'
  have hsq : ‖readML s hs2 c' (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd))‖^2 ≤
      physRowConst ν^3*‖readML (prevSlots s2') (prevSlots_inj s2' hs2') c' (WithLp.toLp 2 Y : Ten J (d+1))‖^2 := by
    rw [← sum_norm_qReadM s hs2 dd]
    simp_rw [qReadM_insJ_dis s hs2 (riseSlots σ) hdis dd dd c' _ _ (riseTen Y σ dd)]
    refine (sum_le_sum fun i _ => insJ_norm_le (riseSlots σ) dd _ hP (epr_bessel hν hε hs) hP
      (epr_length hν hε hs) _).trans ?_
    rw [← mul_sum,sum_comm]
    simp_rw [sum_norm_qReadM s hs2 dd]
    refine (mul_le_mul_of_nonneg_left (riseTen_read_sq σ s2' hs2' Y dd c') (by positivity)).trans (le_of_eq ?_)
    ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at h1

/-- **Two old legs read, under the two-leg readings of the previous level.** -/
theorem two_old_rd (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (dd : J) {τ : ℝ} (hτ : 0 ≤ τ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k))
    (Y : SlotArray J (d+1)) {T A : ℝ} (hY : TwoRd hν hε hs (WithLp.toLp 2 Y : Ten J (d+1)) T A) (hτT : τ ≤ T) :
    ‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (fun k i => offCol U (p k) (τm k) i)
        (NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd)))‖ ≤
      Real.sqrt (physRowConst ν^3)*(A*brk n 0) := by
  refine (two_old_pt hν hε hs hn σ s2' hs2' dd hτ _ Y).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have e : (fun k i => mflow (D) τ (offCol U (p k) (τm k) i))=rdCol hν hε hs (fun _ => τ) p τm := rfl
  rw [e]
  exact hY (prevSlots s2') (prevSlots_inj s2' hs2') 0 (fun _ => τ) le_rfl (fun _ => hτ) (fun _ => hτT) p τm hτm

end

end SlabHeat3D
