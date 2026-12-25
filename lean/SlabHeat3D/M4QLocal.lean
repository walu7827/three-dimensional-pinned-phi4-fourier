import SlabHeat3D.M4Ret2FrzF
import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.Read192Product
import SlabHeat3D.Local215Roots
import SlabHeat3D.M4Locality
import SlabHeat3D.Read192Birth

/-!
# M4: quantitative finite-range truncation of exponentially local matrices

growing.tex, proof of le:gr-identities: "In this short interval the read one-leg matrices may be
restricted to distance `n^{2/10000}` at cost `e^{C(1+t)-cn^{2/10000}}`". The fixed-degree R22
estimates use only the qualitative locality `Local194` (some radius for each accuracy). For growing
degree the radius must be explicit: a matrix with `|X_{ij}|≤Le^{-t·d(i,j)}` (slab distance) is,
after cutting at `r` steps, within `L e^{-tr/2}(2(1+2/t))^3` in operator norm (`trunc_slab`,
Schur test), and the cut matrix is `r`-near (`near192`).
-/

namespace SlabHeat3D
open Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The matrix cut at `r` slab steps. -/
noncomputable def cutR (X : Matrix I I ℝ) (r : ℕ) : Matrix I I ℝ :=
  fun i j => if slabSteps i j ≤ r then X i j else 0

theorem cutR_near (X : Matrix I I ℝ) (r : ℕ) : EulerSum.near192 id id r (cutR X r) := by
  intro i j h
  simp only [cutR]
  rw [if_neg (by simpa using h.not_ge)]

/-- One exponential row sum over the slab. -/
theorem slab_exp_sum (i : I) {s : ℝ} (hs : 0<s) :
    ∑ j : I,Real.exp (-s*slabDistance i j) ≤ (2*(1+1/s))^3 :=
  (sum_le_sum fun j _ => Real.exp_le_exp.mpr (by
    have := torus_le_slab i j; nlinarith)).trans (torus_exp_sum i hs)

/-- **Quantitative truncation.** -/
theorem trunc_slab (X : Matrix I I ℝ) {t L : ℝ} (ht : 0<t) (hL : 0 ≤ L)
    (hX : ∀ i j,|X i j| ≤ L*Real.exp (-t*slabDistance i j)) (r : ℕ) :
    ‖X-cutR X r‖ ≤ L*Real.exp (-t*r/2)*(2*(1+1/(t/2)))^3 := by
  set S := (2*(1+1/(t/2)))^3
  have hS : 0 ≤ S := by positivity
  set R := L*Real.exp (-t*r/2)*S
  have hR : 0 ≤ R := by positivity
  have entry : ∀ i j,|(X-cutR X r) i j| ≤ L*Real.exp (-t*r/2)*Real.exp (-(t/2)*slabDistance i j) := by
    intro i j
    simp only [Matrix.sub_apply,cutR]
    split_ifs with h
    · simp only [sub_self,abs_zero]; positivity
    · rw [sub_zero]
      refine (hX i j).trans ?_
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hL
      apply Real.exp_le_exp.mpr
      have : (r:ℝ) ≤ slabDistance i j := by unfold slabDistance; exact_mod_cast (by omega : r ≤ slabSteps i j)
      nlinarith
  have row : ∀ i,∑ j,|(X-cutR X r) i j| ≤ R := by
    intro i
    refine (sum_le_sum fun j _ => entry i j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (slab_exp_sum i (by positivity)) (by positivity)
  have col : ∀ j,∑ i,|(X-cutR X r) i j| ≤ R := by
    intro j
    refine (sum_le_sum fun i _ => entry i j).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => ?_).trans (slab_exp_sum j (by positivity)))
      (by positivity)
    rw [show slabDistance i j=slabDistance j i by unfold slabDistance; rw [slab_steps_symm]]
  have hb : ArrayOperatorBound (X-cutR X r) (Real.sqrt (R*R)) := by
    intro v
    rw [Real.sq_sqrt (by positivity)]
    exact EulerSum.schur_rc _ hR row col v
  have := EulerSum.op192 (Real.sqrt_nonneg _) hb
  rwa [Real.sqrt_mul_self hR] at this

/-- **The energy root and its inverse, cut at `r` steps**, uniformly in the slab and the coupling. -/
theorem root_trunc {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (r : ℕ),
      let U := hartreeEnergyRoot n M p zero_le_one a s
      ‖U-cutR U r‖ ≤ L*Real.exp (-t*r/2)*(2*(1+1/(t/2)))^3 ∧
        ‖U⁻¹-cutR U⁻¹ r‖ ≤ L*Real.exp (-t*r/2)*(2*(1+1/(t/2)))^3 := by
  obtain ⟨t,ht,L,hL,h⟩ := EulerSum.roots_decay215 p
  refine ⟨t,ht,L,hL,fun n M _ ε a s r => ⟨?_,?_⟩⟩
  · exact trunc_slab _ ht hL.le (fun i j => (h n M a s i j).1) r
  · exact trunc_slab _ ht hL.le (fun i j => (h n M a s i j).2) r

local notation "J" => SlabCoord I

/-- A matrix on energy coordinates cut at `r` steps between the sites. -/
noncomputable def cutJ (X : Matrix J J ℝ) (r : ℕ) : Matrix J J ℝ :=
  fun a b => if slabSteps (coordSite a) (coordSite b) ≤ r then X a b else 0

theorem cutJ_near (X : Matrix J J ℝ) (r : ℕ) : EulerSum.near192 EulerSum.site192 EulerSum.site192 r (cutJ X r) := by
  intro a b h
  have e : ∀ c : J,EulerSum.site192 c=coordSite c := fun c => by cases c <;> rfl
  simp only [cutJ]
  rw [if_neg (by rw [← e,← e]; simpa using h.not_ge)]

/-- **Quantitative truncation on energy coordinates**; only off-site entries need the bound. -/
theorem trunc_coord (X : Matrix J J ℝ) {t L : ℝ} (ht : 0<t) (hL : 0 ≤ L)
    (hX : ∀ a b,0<coordDist a b → |X a b| ≤ L*Real.exp (-t*coordDist a b)) (r : ℕ) :
    ‖X-cutJ X r‖ ≤ L*Real.exp (-t*r/2)*(2*(2*(1+1/(t/2)))^3) := by
  set S := 2*(2*(1+1/(t/2)))^3
  have hS : 0 ≤ S := by positivity
  set R := L*Real.exp (-t*r/2)*S
  have hR : 0 ≤ R := by positivity
  have entry : ∀ a b,|(X-cutJ X r) a b| ≤ L*Real.exp (-t*r/2)*Real.exp (-(t/2)*coordDist a b) := by
    intro a b
    simp only [Matrix.sub_apply,cutJ]
    split_ifs with h
    · simp only [sub_self,abs_zero]; positivity
    · rw [sub_zero]
      have hd : (r:ℝ)<coordDist a b := by
        unfold coordDist slabDistance; exact_mod_cast (by omega : r<slabSteps (coordSite a) (coordSite b))
      refine (hX a b (lt_of_le_of_lt (Nat.cast_nonneg r) hd)).trans ?_
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hL
      apply Real.exp_le_exp.mpr
      nlinarith
  have row : ∀ a,∑ b,|(X-cutJ X r) a b| ≤ R := by
    intro a
    refine (sum_le_sum fun b _ => entry a b).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (coord_exponential_sum a (by positivity)) (by positivity)
  have col : ∀ b,∑ a,|(X-cutJ X r) a b| ≤ R := by
    intro b
    refine (sum_le_sum fun a _ => entry a b).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => ?_).trans (coord_exponential_sum b (by positivity)))
      (by positivity)
    rw [show coordDist a b=coordDist b a by unfold coordDist slabDistance; rw [slab_steps_symm]]
  have hb : ArrayOperatorBound (X-cutJ X r) (Real.sqrt (R*R)) := by
    intro v
    rw [Real.sq_sqrt (by positivity)]
    exact EulerSum.schur_rc _ hR row col v
  have := EulerSum.op192 (Real.sqrt_nonneg _) hb
  rwa [Real.sqrt_mul_self hR] at this

/-- **The drift `C^T` cut at `r` steps**, uniformly in the slab and the coupling. -/
theorem drift_trunc {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (r : ℕ),
      let C := (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ
      ‖C-cutJ C r‖ ≤ L*Real.exp (-t*r/2)*(2*(2*(1+1/(t/2)))^3) := by
  obtain ⟨t,ht,L,hL,h⟩ := EulerSum.roots_decay215 p
  refine ⟨t,ht,L,hL,fun n M _ ε a s r => trunc_coord _ ht hL.le ?_ r⟩
  intro x y hxy
  set U := hartreeEnergyRoot n M p zero_le_one a s
  have hU : ∀ i k : Site n M,|U i k| ≤ L*Real.exp (-t*slabDistance i k) := fun i k => (h n M a s i k).1
  have hsym : ∀ i k : Site n M,slabDistance i k=slabDistance k i := fun i k => by
    unfold slabDistance; rw [slab_steps_symm]
  cases x with
  | inl i => cases y with
    | inl k => simp [energyDriftMatrix,Matrix.transpose_apply]; positivity
    | inr k =>
      simp only [energyDriftMatrix,Matrix.transpose_apply,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,abs_neg,
        coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
      rw [hsym]; exact hU k i
  | inr i => cases y with
    | inl k =>
      simp only [energyDriftMatrix,Matrix.transpose_apply,Matrix.fromBlocks_apply₁₂,coordDist,coordSite,
        Sum.elim_inl,Sum.elim_inr,id]
      rw [hsym]; exact hU k i
    | inr k =>
      have hne : i ≠ k := by
        rintro rfl; simp [coordDist,coordSite,slab_distance_self] at hxy
      simp only [energyDriftMatrix,Matrix.transpose_apply,Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,
        Matrix.diagonal_apply_ne _ (Ne.symm hne),neg_zero,abs_zero]
      positivity

end SlabHeat3D
