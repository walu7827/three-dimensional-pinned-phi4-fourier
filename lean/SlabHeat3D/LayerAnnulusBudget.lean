import SlabHeat3D.WaveTailBound
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

def frontBudget (Q : ℝ) (V : ℕ → ℂ) (j : ℕ) :=
  ∑ r ∈ range j,layerCost Q r*‖V r‖

private theorem weighted_exponential_sum {α C : ℝ} (ha : 0<α) (hc : 0≤C) (m : ℕ) :
    (∑ r ∈ range m,layerCost (Real.exp (α/4)) r*(C*Real.exp (-α*(r:ℝ))))≤
      C*Real.exp (α/2)*(1/(1-Real.exp (-(α/2)))^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (exponential_first_moment_prefix (half_pos ha) m)
    (mul_nonneg hc (Real.exp_pos _).le))
  rw [mul_sum]
  apply le_of_eq; apply sum_congr rfl; intro r _
  unfold layerCost
  rw [←Real.exp_nat_mul]
  push_cast
  rw [show (2*(r:ℝ)+2)*(α/4)=α/2+(-(α/2)*r)-(-α*r) by ring,Real.exp_sub,Real.exp_add]
  field_simp

private theorem tail_budget_of_decay {α C : ℝ} (ha : 0<α) (hc : 0≤C) (V : ℕ → ℂ)
    {n s j : ℕ} (sj : s≤j) (jn : j≤n)
    (loc : ∀ r,s≤r → r≤n → ‖V r‖≤C*Real.exp (-α*((n-r:ℕ):ℝ))) :
    tailBudget (Real.exp (α/4)) V s (j-s)≤C*Real.exp (α/2)*(1/(1-Real.exp (-(α/2)))^2) := by
  let Q := Real.exp (α/4)
  have hQ : 1≤Q := Real.one_le_exp (by positivity)
  let f := fun r : ℕ => layerCost Q r*(C*Real.exp (-α*(r:ℝ)))
  let m := n-s+1
  calc
    _ ≤ ∑ r ∈ range (j-s),f (m-1-r) := by
      apply sum_le_sum; intro r hr
      have lt := mem_range.mp hr
      rw [show m-1-r=n-(s+r) by dsimp [m]; omega]
      exact mul_le_mul (layer_cost_mono hQ (by omega)) (loc _ (by omega) (by omega))
        (norm_nonneg _) (by unfold layerCost; exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hQ) _))
    _ ≤ ∑ r ∈ range m,f (m-1-r) := sum_le_sum_of_subset_of_nonneg
      (range_mono (by dsimp only [m]; omega)) (fun _ _ _ => by dsimp only [f,Q,layerCost]; positivity)
    _ = ∑ r ∈ range m,f r := sum_range_reflect f m
    _ ≤ _ := weighted_exponential_sum ha hc m

/-- The left part is charged from the left face. After that layer ends,
all nonzero contrast is charged from the right face. This gives one
strict annulus before the sizes, sites and modes are chosen. -/
theorem physical_annulus_budget {ν e : ℝ} (hν : 0<ν) (sm : 3*e<ν^4) :
    ∃ Q H : ℝ,1<Q ∧ 0<H ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤e) (hs : 3*ε<ν^4),
      let V := cutMassContrast hν hε hs n M
      frontBudget Q V (n/5+1)≤H*ε ∧
      ∀ j,j≤n → let s := min j (n/5+1)
        tailBudget Q V s (j-s)≤H*ε := by
  have hg : (0:ℝ)≤1 := by norm_num
  obtain ⟨α,ha,C,hC,loc⟩ := physical_hartree_boundary_layer hν hg sm
  let Q := Real.exp (α/4)
  let L := Real.exp (α/2)*(1/(1-Real.exp (-(α/2)))^2)
  have lp : 0≤L := by dsimp only [L]; positivity
  refine ⟨Q,1+C*L,Real.one_lt_exp_iff.mpr (by positivity),by positivity,?_⟩
  intro n M inst ε hε he hs V
  have last : C*ε*Real.exp (α/2)*(1/(1-Real.exp (-(α/2)))^2)≤(1+C*L)*ε := by
    dsimp only [L]; linarith only [hε]
  have point (r : ℕ) (rn : r≤n) :
      ‖V r‖≤C*ε*Real.exp (-α*((if r≤n/5 then r else n-r : ℕ):ℝ)) := by
    let l : Fin (n+1) := ⟨r,Nat.lt_succ_of_le rn⟩
    simp only [V,cutMassContrast,layerContrast,dif_pos rn,cutoffLayers,cutoffProfile]
    by_cases near : endDepth l≤n/5
    · have dep : endDepth l=(if r≤n/5 then r else n-r) := by
        change min r (n-r)≤n/5 at near
        change min r (n-r)=_
        split <;> omega
      rw [if_pos near,Complex.norm_real,Real.norm_eq_abs,←dep]
      exact loc n M ε hε he (l,0)
    rw [if_neg near,sub_self,mul_zero,Complex.ofReal_zero,norm_zero]; positivity
  constructor
  · apply le_trans _ ((weighted_exponential_sum ha (mul_nonneg hC hε) (n/5+1)).trans last)
    apply sum_le_sum; intro r hr
    have h := mem_range.mp hr
    have b := point r (by omega)
    rw [if_pos (by omega : r≤n/5)] at b
    exact mul_le_mul_of_nonneg_left b (by unfold layerCost; positivity)
  · intro j jn s
    by_cases h : j≤n/5+1
    · simp only [s,min_eq_left h,Nat.sub_self,tailBudget,range_zero,sum_empty]; positivity
    apply le_trans _ last
    apply tail_budget_of_decay ha (mul_nonneg hC hε) V (min_le_left ..) jn
    intro r sr rn
    have b := point r rn
    rwa [if_neg (by omega : ¬r≤n/5)] at b

end
end SlabHeat3D
