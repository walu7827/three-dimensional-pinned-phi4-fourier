import SlabHeat3D.Multi194Result
import SlabHeat3D.GradeGradientPower
import SlabHeat3D.ProjectedGramBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M L : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (L+1)
local notation "F₀" => lowGramColumn (n:=n) (M:=M) (L:=L) (k:=L+1) p zero_le_one a s

/-- R22 (194). Stack all lower degrees in the same factorial metric
used by the normal equations. The two applications have c = 1 and
c = √((L+1)!), respectively. -/
theorem column194 (K : X) {c : ℝ} (hc : 0≤c)
    (le : ∀ k : Fin (L+1),c≤gramScale k.val (L+1)) :
    cMass (F₀ ((c:ℂ) • K)).val ≤
      (∑ k : Fin (L+1),layerSize (act194 (energyAppellGram U γ (k:=k.val)) K))^2*V := by
  let f := fun k : Fin (L+1) => act194 (energyAppellGram U γ (k:=k.val)) K
  have row (k : Fin (L+1)) :
      (fun x => (F₀ ((c:ℂ) • K)).val ⟨k,x⟩) =
        ((c/gramScale k.val (L+1):ℝ):ℂ) • f k := by
    funext x
    simp only [lowGramColumn,normalizedGram,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_div,f,act194,mul_sum]
    exact sum_congr rfl (fun y _ => by ring)
  have w (k : Fin (L+1)) :
      cLength (fun x => (F₀ ((c:ℂ) • K)).val ⟨k,x⟩)≤cLength (f k) := by
    have pos := lt_of_lt_of_le zero_lt_one (gram_scale_one k.val (L+1))
    rw [row,coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hc pos.le)]
    exact mul_le_of_le_one_left (coeff_nonneg _) ((div_le_one pos).mpr (le k))
  have vp : 0<V := slab_volume_pos
  change cMass _ ≤ (∑ k, cLength (f k)/Real.sqrt V)^2*V
  rw [←sum_div,div_pow,Real.sq_sqrt vp.le,div_mul_cancel₀ _ vp.ne',cMass,Fintype.sum_sigma]
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_sq_le_sq_sum_of_nonneg (fun k _ => coeff_nonneg (f k)))
  have h := pow_le_pow_left₀ (coeff_nonneg _) (w k) 2
  rw [c_length_sq] at h
  exact h

theorem columns194 (K : X) {r : ℝ}
    (h : (∑ k : Fin (L+1),layerSize (act194 (energyAppellGram U γ (k:=k.val)) K))≤r) :
    cMass (F₀ K).val≤r^2*V ∧ cMass (F₀ (factorialInput K)).val≤r^2*V := by
  have e := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => layer_size_nonneg _) h 2)
    (slab_volume_pos (n:=n) (M:=M)).le
  constructor
  · simpa only [Complex.ofReal_one,one_smul] using
      (column194 p a s K zero_le_one (fun k => gram_scale_one _ _)).trans e
  · apply (column194 p a s K (Real.sqrt_nonneg ((L+1).factorial:ℝ)) ?_).trans e
    intro k
    apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
    have q : (1:ℝ)≤k.val.factorial := by exact_mod_cast Nat.factorial_pos _
    simpa using Real.sqrt_le_sqrt q

end
end SlabHeat3D.EulerSum
