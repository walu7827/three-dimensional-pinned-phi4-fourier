import SlabHeat3D.M4Theta
import SlabHeat3D.M4WeakReverse
import SlabHeat3D.M4GrV

/-!
# M4: `Θ` on the orthogonal realization and on the drift

growing.tex, le:gr-weak: `Θ` "preserves the degrees and the three-leg readings".
On coefficients `Θ` is the sign `∏σ(t_r)` (`σ=+1` on positions, `-1` on
momenta): `Θ O_j a=O_j(σa)` (`theta_slotObservable`). On the drift legs
`σC^Tσ=C` (the energy root is symmetric), so `Θ𝖢_jΘ=𝖢_j^*`
(`revT_cSum_drift`).
-/

namespace SlabHeat3D
open MeasureTheory Function Finset Matrix Tensor
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The sign on tensors -/

section tensor
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem Tensor.revT_legOp (σ : J → ℝ) {A B : Matrix J J ℝ} (hAB : ∀ a b,σ a*A a b=B a b*σ b)
    (r : Fin j) (K : Ten J j) : revT σ (legOp A r K)=legOp B r (revT σ K) := by
  ext t
  simp only [revT,WithLp.ofLp_toLp,legOp_apply,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have e1 : ∏ i,σ (t i)=σ (t r)*∏ i ∈ ({r}ᶜ : Finset (Fin j)),σ (t i) :=
    Fintype.prod_eq_mul_prod_compl r _
  have e2 : ∏ i,σ (update t r s i)=σ s*∏ i ∈ ({r}ᶜ : Finset (Fin j)),σ (t i) := by
    rw [Fintype.prod_eq_mul_prod_compl r,update_self]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [update_of_ne (by simpa using hi)]
  rw [e1,e2]
  have := hAB (t r) s
  calc σ (t r)*(∏ i ∈ ({r}ᶜ : Finset (Fin j)),σ (t i))*(A (t r) s*K.ofLp (update t r s))
      = (σ (t r)*A (t r) s)*(∏ i ∈ ({r}ᶜ : Finset (Fin j)),σ (t i))*K.ofLp (update t r s) := by ring
    _ = _ := by rw [this]; ring

theorem Tensor.revT_cSum (σ : J → ℝ) {A B : Matrix J J ℝ} (hAB : ∀ a b,σ a*A a b=B a b*σ b)
    (K : Ten J j) : revT σ (cSum A K)=cSum B (revT σ K) := by
  have hl : ∀ K' : Ten J j,revT σ K'=WithLp.toLp 2 fun t => (∏ r,σ (t r))*K'.ofLp t := fun _ => rfl
  simp only [cSum,ContinuousLinearMap.sum_apply]
  have : ∀ (s : Finset (Fin j)),revT σ (∑ l ∈ s,legOp A l K)=∑ l ∈ s,revT σ (legOp A l K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext t; simp [revT]
    | insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,← ih]
      ext t; simp [revT,mul_add]
  rw [this]
  exact sum_congr rfl fun l _ => revT_legOp σ hAB l K

theorem Tensor.norm_revT (σ : J → ℝ) (hσ : ∀ u,σ u^2=1) (K : Ten J j) : ‖revT σ K‖=‖K‖ := by
  have h2 : ‖revT σ K‖^2=‖K‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun t _ => ?_
    simp only [revT,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mul_pow,← prod_pow,hσ,prod_const_one,one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

end tensor

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Θ" => momentumReverse (n:=n) (M:=M)

omit [NeZero M] in
theorem momentumSign_sq' (u : J) : momentumSign u^2=1 := by cases u <;> simp [momentumSign]

/-- `σ_aC_{ba}=C_{ab}σ_b` for the energy drift, `U` symmetric. -/
theorem drift_sign_T {U : Matrix I I ℝ} (hu : Uᵀ=U) (a b : J) :
    momentumSign a*(energyDriftMatrix U)ᵀ a b=energyDriftMatrix U a b*momentumSign b := by
  have e (i j : I) : U j i=U i j := congrArg (fun V => V i j) hu
  rw [transpose_apply]
  cases a <;> cases b <;>
    simp [energyDriftMatrix,momentumSign,Matrix.fromBlocks,Matrix.diagonal,eq_comm]
  all_goals first | exact e _ _ | (split <;> simp_all) | skip

/-- **`Θ𝖢_jΘ=𝖢_j^*`** on coefficient tensors. -/
theorem revT_cSum_drift {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (K : Ten J j) :
    revT momentumSign (cSum (energyDriftMatrix U)ᵀ K)=cSum (energyDriftMatrix U) (revT momentumSign K) :=
  revT_cSum momentumSign (drift_sign_T hu) K

/-! ### `Θ` on the realization -/

/-- The sign `σ^{⊗d}` on slot arrays. -/
def signT {d : ℕ} (a : SlotArray J d) : SlotArray J d := fun t => slotWeight momentumSign t*a t

theorem toLp_signT {d : ℕ} (a : SlotArray J d) :
    (WithLp.toLp 2 (signT a) : Ten J d)=revT momentumSign (WithLp.toLp 2 a) := rfl

theorem signT_symm {d : ℕ} {a : SlotArray J d} (ha : SlotSymmetric a) : SlotSymmetric (signT a) := by
  intro p t
  simp only [signT,ha p t]
  congr 1
  exact Equiv.prod_comp p (fun i => momentumSign (t i))

theorem energySlots_reverse (U : Matrix I I ℝ) {d : ℕ} (a : SlotArray J d) :
    energySlots U a ∘ Θ=energySlots U (signT a) := by
  funext x
  have e (u : J) : energyChart U (Θ x) u=energyChart U x u*momentumSign u := by
    cases u <;> simp [energyChart,momentumReverse,momentumSign]
  simp only [Function.comp_apply,energySlots,slotEval,slotPair,signT]
  refine sum_congr rfl fun t _ => ?_
  simp only [slotWeight,e,prod_mul_distrib]
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg hε
local notation "O" => slotObservable hν hg hε

theorem thetaH_next_mem {d : ℕ} {f : H} (hf : f ∈ Q d) : thetaH ν g ε f ∈ Q d := by
  have h2 : thetaH ν g ε f ∈ (PS d)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← thetaH_inner]
    exact (Submodule.mem_orthogonal _ _).mp hf.2 _ (thetaH_mem hν hg hε hw)
  exact ⟨thetaH_mem hν hg hε hf.1,h2⟩

/-- **`Θ O_j a=O_j(σa)`.** -/
theorem theta_slotObservable (U : Matrix I I ℝ) {d : ℕ} (a : SlotArray J (d+2)) :
    thetaH ν g ε (O U a).val=(O U (signT a)).val := by
  change thetaH ν g ε (gibbsGradeProjection hν hg hε d _)=gibbsGradeProjection hν hg hε d _
  unfold gibbsGradeProjection
  rw [show ∀ v : H,thetaH ν g ε ((Q d).starProjection v)=(Q d).starProjection (thetaH ν g ε v) from
    fun v => (starProjection_comm (Q d) (thetaH ν g ε).toContinuousLinearMap thetaH_inner
      (fun _ h => thetaH_next_mem hν hg hε h) v).symm]
  congr 1
  change thetaH ν g ε ((physical_trial_L2 hν hg hε (energy_slots_degree U a).temperate).toLp _)=
    (physical_trial_L2 hν hg hε (energy_slots_degree U (signT a)).temperate).toLp _
  rw [thetaH_toLp]
  congr 1
  exact energySlots_reverse U a

end

end SlabHeat3D
