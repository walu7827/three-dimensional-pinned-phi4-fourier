import SlabHeat3D.M4Ret2FrzF
import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.Read192Product
import SlabHeat3D.Local215Roots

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
open scoped Matrix.Norms.L2Operator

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

end SlabHeat3D
