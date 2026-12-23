import SlabHeat3D.M4TwoProp
import SlabHeat3D.M4RiseMeet
import SlabHeat3D.M4NearInv

/-!
# M4: le:twoleg on the slab, a marked leg is new

propagator.tex, proof of le:twoleg: "If at least one marked leg is new ... The marked new leg
contributes a harmonic two-time covariance from `i` to the reading site, whose largest entry is
at most `C(1+t+h)^{-14/13}` by Corollary co:mixed. The other marked leg is controlled by its
row-stacking norm, and the remaining legs act boundedly."

One insertion term of the rise (`rise_split`), propagated for the time `τ` (`exp_insJ`), is
read at two slots `s` by the propagated columns `e^{h_kC}b^{p_k}_{τ_k(i)}`. If a marked slot is
one of the three new slots, then
`∑_q(D_se^{τ𝖢}E_J riseTen)_q²≤P³(Kϱ(τ+h₀))²‖x‖²` (`two_new_slab`), `h₀≤h_k`:
the entry `a_l·e^{(τ+h)C}c` is the mixed covariance (`slab_entry_le`), the propagated new
columns keep the Bessel and length bounds of the physical rows, and the propagation of the
remaining legs is a contraction (`opNorm_exp_le`).
-/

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

/-- The propagated new column `e^{τCᵀ}a_l`. -/
def newCol (τ : ℝ) (l : I) : J → ℝ := flowMat (D)ᵀ τ *ᵥ energyPositionRow U⁻¹ l

/-- **The entry of a new leg**: `|e^{τCᵀ}a_l·e^{hC}c(i)|≤Kϱ(τ+h)`. -/
theorem newCol_entry {C τ h : ℝ} (hc : 0<C) (hτ : 0 ≤ τ) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (τ+h),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Bool) (τm : I → Option I) (l i : I) :
    |newCol hν hε hs τ l ⬝ᵥ mflow (D) h (offCol U p τm i)| ≤ EulerSum.mixedCost44 ν C*markDecay (τ+h) := by
  have e : newCol hν hε hs τ l ⬝ᵥ mflow (D) h (offCol U p τm i)=
      siteReadingRow U⁻¹ false l ⬝ᵥ mflow (D) (τ+h) (offCol U p τm i) := by
    rw [newCol,flowMat_mulVec,mflow_dual,transpose_transpose,mflow_add,position_site_row]
  rw [e]
  exact slab_entry_le hν hε hs hc (by linarith) decay false p τm l i

theorem newCol_bessel {τ : ℝ} (hτ : 0 ≤ τ) (v : J → ℝ) :
    ∑ l,(v ⬝ᵥ newCol hν hε hs τ l)^2 ≤ physRowConst ν*(v ⬝ᵥ v) := by
  have e : ∀ l,v ⬝ᵥ newCol hν hε hs τ l=mflow (D) τ v ⬝ᵥ siteReadingRow U⁻¹ false l := by
    intro l
    rw [newCol,flowMat_mulVec,← position_site_row,dotProduct_comm]
    have := mflow_dual (D) τ v (siteReadingRow U⁻¹ false l)
    rw [this,dotProduct_comm]
  simp_rw [e]
  exact (site_row_bessel hν hε hs false _).trans (mul_le_mul_of_nonneg_left
    (mflow_contract _ _ (slab_drift_dissipative hν hε hs) slab_gamma_nonneg hτ v) (physRowConst_nonneg ν))

theorem newCol_length {τ : ℝ} (hτ : 0 ≤ τ) (l : I) :
    newCol hν hε hs τ l ⬝ᵥ newCol hν hε hs τ l ≤ physRowConst ν := by
  have hAT := transpose_dissipative _ _ (slab_drift_dissipative (n:=n) (M:=M) hν hε hs)
  rw [newCol,flowMat_mulVec,← position_site_row]
  exact (mflow_contract _ _ hAT slab_gamma_nonneg hτ _).trans (site_row_length hν hε hs false l)

/-- The propagated rise inputs keep `∑_l‖w_l‖²≤‖x‖²`. -/
theorem riseTen_exp_norm (hn : 0<n) {d : ℕ} (a : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ l,‖NormedSpace.exp (τ • ∑ r ∈ outJ (riseSlots σ),legOp (D)ᵀ r) (riseTen a σ dd l)‖^2 ≤
      ‖(WithLp.toLp 2 a : Ten J (d+1))‖^2 := by
  refine le_trans (sum_le_sum fun l _ => ?_) (riseTen_norm a σ dd)
  have h := (ContinuousLinearMap.le_opNorm _ (riseTen a σ dd l)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (opNorm_exp_le hn (root_symm hν zero_le_one hε hs) (outJ (riseSlots σ)) hτ))
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The propagated reading columns `e^{h_kC}b^{p_k}_{τ_k(i)}`. -/
def rdCol (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) : Fin 2 → I → J → ℝ :=
  fun k i => mflow (D) (h k) (offCol U (p k) (τm k) i)

theorem rd_entry' {C τ h0 : ℝ} (hc : 0<C) (hτ : 0 ≤ τ) (h : Fin 2 → ℝ) (hh0 : 0 ≤ h0) (hh : ∀ k,h0 ≤ h k)
    (decay : ∀ k,∀ u ∈ Set.Icc (0:ℝ) (τ+h k),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (k : Fin 2) (l i : I) :
    |newCol hν hε hs τ l ⬝ᵥ rdCol hν hε hs h p τm k i| ≤ EulerSum.mixedCost44 ν C*markDecay (τ+h0) := by
  have h1 := newCol_entry hν hε hs hc hτ (hh0.trans (hh k)) (decay k) (p k) (τm k) l i
  have hk := hh k
  refine h1.trans (mul_le_mul_of_nonneg_left (mark_decay_anti (by linarith) (by linarith))
    (EulerSum.mixed_cost_pos hc).le)

/-- **Both marked slots are new.** -/
theorem meet2_slab {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (sJ : Fin 3 → Fin j) (hsJ : Injective sJ)
    (dd : J) {C τ h0 : ℝ} (hc : 0<C) (hτ : 0 ≤ τ) (h : Fin 2 → ℝ) (hh0 : 0 ≤ h0) (hh : ∀ k,h0 ≤ h k)
    (decay : ∀ k,∀ u ∈ Set.Icc (0:ℝ) (τ+h k),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) (w : I → Ten J j)
    {k1 k2 k3 : Fin 3} (hk : k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3) (h0' : s2 0=sJ k1) (h1' : s2 1=sJ k2) :
    ∑ q,readM s2 hs2 (rdCol hν hε hs h p τm) (insJ sJ dd (fun _ l => newCol hν hε hs τ l) w) q^2 ≤
      physRowConst ν*((EulerSum.mixedCost44 ν C*markDecay (τ+h0))^2*(physRowConst ν*physRowConst ν))*
        ∑ l,‖w l‖^2 := by
  set π := perm3 k1 k2 k3 hk
  rw [← insJ_perm sJ hsJ π,insJ_rev _ (perm_inj sJ hsJ π)]
  have e0 : (sJ ∘ π) 0=s2 0 := by simp [π,h0']
  have e1 : (sJ ∘ π) 1=s2 1 := by simp [π,h1']
  rw [e0,e1]
  have hu : (sJ ∘ π) 2 ∉ Set.range s2 := by
    rintro ⟨k,hk'⟩
    have e2 : (sJ ∘ π) 2=sJ k3 := by simp [π]
    rw [e2] at hk'
    fin_cases k
    · exact hk.2.1 (hsJ (h0'.symm.trans hk'))
    · exact hk.2.2 (hsJ (h1'.symm.trans hk'))
  have hP := physRowConst_nonneg ν
  exact two_meet_two s2 hs2 dd hu (rdCol hν hε hs h p τm) _ _ _ w
    (fun i l => rd_entry' hν hε hs hc hτ h hh0 hh decay p τm 0 l i)
    (fun v => slab_prop_bessel hν hε hs (p 1) (τm 1) (hτm 1) (hh0.trans (hh 1)) v)
    (fun l => newCol_length hν hε hs hτ l) hP hP hP (fun v => newCol_bessel hν hε hs hτ v)

/-- **One marked slot is new**, the first. -/
theorem meet1_slab {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (sJ : Fin 3 → Fin j) (hsJ : Injective sJ)
    (dd : J) {C τ h0 : ℝ} (hc : 0<C) (hτ : 0 ≤ τ) (h : Fin 2 → ℝ) (hh0 : 0 ≤ h0) (hh : ∀ k,h0 ≤ h k)
    (decay : ∀ k,∀ u ∈ Set.Icc (0:ℝ) (τ+h k),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) (w : I → Ten J j)
    {k1 : Fin 3} (h0' : s2 0=sJ k1) (h1' : s2 1 ∉ Set.range sJ) :
    ∑ q,readM s2 hs2 (rdCol hν hε hs h p τm) (insJ sJ dd (fun _ l => newCol hν hε hs τ l) w) q^2 ≤
      (physRowConst ν*physRowConst ν)*(EulerSum.mixedCost44 ν C*markDecay (τ+h0))^2*physRowConst ν*
        ∑ l,‖w l‖^2 := by
  obtain ⟨k2,k3,hk⟩ := fin3_other k1
  set π := perm3 k1 k2 k3 hk
  rw [← insJ_perm sJ hsJ π,insJ_rev _ (perm_inj sJ hsJ π)]
  have e0 : (sJ ∘ π) 0=s2 0 := by simp [π,h0']
  rw [e0]
  have hu : ∀ k',k' ≠ k1 → sJ k' ∉ Set.range s2 := by
    rintro k' hk' ⟨k,hk''⟩
    fin_cases k
    · exact hk' (hsJ (h0'.symm.trans hk'')).symm
    · exact h1' ⟨k',hk''.symm⟩
  have hP := physRowConst_nonneg ν
  exact two_meet_one s2 hs2 dd (hu k2 hk.1.symm) (hu k3 hk.2.1.symm) (rdCol hν hε hs h p τm) _ _ _ w
    (fun i l => rd_entry' hν hε hs hc hτ h hh0 hh decay p τm 0 l i)
    (fun v => slab_prop_bessel hν hε hs (p 1) (τm 1) (hτm 1) (hh0.trans (hh 1)) v)
    hP (fun v => newCol_bessel hν hε hs hτ v) hP (fun l => newCol_length hν hε hs hτ l)

theorem riseSlots_inj {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) : Injective (riseSlots σ) := by
  intro k k' e
  by_contra h
  exact riseSlots_ne σ h e

/-- **le:twoleg on the slab, a marked leg is new**: one propagated insertion term of the rise,
read at two slots of which at least one is new, is at most `P³(Kϱ(τ+h₀))²‖x‖²`. -/
theorem two_new_slab (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (σ : Equiv.Perm (Fin (d+3)))
    (dd : J) {C τ h0 : ℝ} (hc : 0<C) (hτ : 0 ≤ τ) (h : Fin 2 → ℝ) (hh0 : 0 ≤ h0) (hh : ∀ k,h0 ≤ h k)
    (decay : ∀ k,∀ u ∈ Set.Icc (0:ℝ) (τ+h k),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k))
    (hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)) (x : SlotArray J (d+1)) :
    ∑ q,readM s2 hs2 (rdCol hν hε hs h p τm) (NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen x σ dd))) q^2 ≤
      physRowConst ν^3*(EulerSum.mixedCost44 ν C*markDecay (τ+h0))^2*‖(WithLp.toLp 2 x : Ten J (d+1))‖^2 := by
  set sJ := riseSlots σ
  have hsJ : Injective sJ := riseSlots_inj σ
  rw [exp_insJ sJ hsJ]
  set w := fun l => NormedSpace.exp (τ • ∑ r ∈ outJ sJ,legOp (D)ᵀ r) (riseTen x σ dd l)
  have hw : ∑ l,‖w l‖^2 ≤ ‖(WithLp.toLp 2 x : Ten J (d+1))‖^2 := riseTen_exp_norm hν hε hs hn x σ dd hτ
  have hP := physRowConst_nonneg ν
  set κ := EulerSum.mixedCost44 ν C*markDecay (τ+h0)
  have hK : 0 ≤ physRowConst ν^3*κ^2 := by positivity
  have fin : ∀ B,B ≤ physRowConst ν^3*κ^2*∑ l,‖w l‖^2 → B ≤ physRowConst ν^3*κ^2*‖(WithLp.toLp 2 x : Ten J (d+1))‖^2 :=
    fun B hB => hB.trans (mul_le_mul_of_nonneg_left hw hK)
  change ∑ q,readM s2 hs2 (rdCol hν hε hs h p τm) (insJ sJ dd (fun _ l => newCol hν hε hs τ l) w) q^2 ≤ _
  apply fin
  by_cases m0 : s2 0 ∈ Set.range sJ <;> by_cases m1 : s2 1 ∈ Set.range sJ
  · obtain ⟨k1,e0⟩ := m0; obtain ⟨k2,e1⟩ := m1
    have hk12 : k1 ≠ k2 := fun e => by subst e; exact absurd (hs2 (e0.symm.trans e1)) (by decide)
    obtain ⟨k3,hk⟩ := fin3_third' k1 k2 hk12
    refine (meet2_slab hν hε hs s2 hs2 sJ hsJ dd hc hτ h hh0 hh decay p τm hτm w ⟨hk12,hk.1,hk.2⟩ e0.symm e1.symm).trans
      (le_of_eq ?_)
    ring
  · obtain ⟨k1,e0⟩ := m0
    refine (meet1_slab hν hε hs s2 hs2 sJ hsJ dd hc hτ h hh0 hh decay p τm hτm w e0.symm m1).trans (le_of_eq ?_)
    ring
  · obtain ⟨k1,e1⟩ := m1
    set π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    rw [← readM_perm_sq s2 hs2 π]
    have hπ0 : π 0=1 := Equiv.swap_apply_left 0 1
    have hπ1 : π 1=0 := Equiv.swap_apply_right 0 1
    have e' : (fun k => rdCol hν hε hs h p τm (π k))=rdCol hν hε hs (h ∘ π) (p ∘ π) (τm ∘ π) := rfl
    rw [e']
    refine (meet1_slab hν hε hs (s2 ∘ π) (permM_inj s2 hs2 π) sJ hsJ dd hc hτ (h ∘ π) hh0 (fun k => hh (π k))
      (fun k => decay (π k)) (p ∘ π) (τm ∘ π) (fun k => hτm (π k)) w (k1:=k1) (by simp [hπ0,e1])
      (by simpa [hπ1] using m0)).trans (le_of_eq ?_)
    ring
  · exfalso; obtain ⟨k,hk⟩ := hmeet
    fin_cases k
    · exact m0 hk
    · exact m1 hk

end

end SlabHeat3D
