import SlabHeat3D.PhysicalFaceBounds
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

theorem two_face_weight_sum {α : ℝ} (ha : 0<α) (n : ℕ) :
    (∑ r ∈ range (n+1), Real.exp (-α*(min r (n-r):ℕ)))≤2/(1-Real.exp (-α))^2 := by
  let f := fun j : ℕ => Real.exp (-α*(j:ℝ))
  have reflectSum : (∑ r ∈ range (n+1),f (n-r))=∑ r ∈ range (n+1),f r := by
    simpa using sum_range_reflect f (n+1)
  have single : (∑ r ∈ range (n+1),f r)≤1/(1-Real.exp (-α))^2 := by
    apply le_trans _ (exponential_first_moment_prefix ha (n+1))
    apply sum_le_sum; intro r _
    change f r≤(1+(r:ℝ))*f r
    linarith only [mul_nonneg (Nat.cast_nonneg r : 0≤(r:ℝ)) (Real.exp_pos (-α*(r:ℝ))).le,
      show (1+(r:ℝ))*f r=f r+(r:ℝ)*Real.exp (-α*(r:ℝ)) by dsimp [f]; ring]
  calc
    _ ≤ ∑ r ∈ range (n+1),(f r+f (n-r)) := by
      apply sum_le_sum; intro r _; by_cases h : r≤n-r
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ ≤ _ := by rw [sum_add_distrib,reflectSum]; linarith only [single,show 2/(1-Real.exp (-α))^2=2*(1/(1-Real.exp (-α))^2) by ring]

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

def cutMassContrast (n M : ℕ) [NeZero M] :=
  layerContrast ε (periodicHartreeValue hν hg hε n M hs) (cutoffLayers n M hν hg hε hs (n/5))

theorem cutoff_total_mass {ν E : ℝ} (hν : 0<ν) (hE : 3*E<ν^4) :
    ∃ H : ℝ,0<H ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (se : ε≤E),
      (∑ r ∈ range (n+1),‖cutMassContrast hν hε (lt_of_le_of_lt (by linarith only [se]) hE) n M r‖)≤H*ε := by
  obtain ⟨α,ha,C,hC,loc⟩ := physical_hartree_boundary_layer hν hg hE
  let L := 2/(1-Real.exp (-α))^2
  have lp : 0≤L := by dsimp [L]; positivity
  refine ⟨1+C*L,by positivity,?_⟩
  intro n M inst ε hε se
  have hs : 3*ε<ν^4 := lt_of_le_of_lt (by linarith only [se]) hE
  let V := cutMassContrast hν hε hs n M
  have point (r : ℕ) (hr : r∈range (n+1)) : ‖V r‖≤C*ε*Real.exp (-α*(min r (n-r):ℕ)) := by
    have rn : r≤n := Nat.le_of_lt_succ (mem_range.mp hr)
    let l : Fin (n+1) := ⟨r,Nat.lt_succ_of_le rn⟩
    simp only [V,cutMassContrast,layerContrast,dif_pos rn,cutoffLayers,cutoffProfile]
    by_cases deep : endDepth l≤n/5
    · rw [if_pos deep,Complex.norm_real,Real.norm_eq_abs]; exact loc n M ε hε se (l,0)
    · rw [if_neg deep]; simp only [sub_self,mul_zero,Complex.ofReal_zero,norm_zero]; positivity
  calc
    _ ≤ ∑ r ∈ range (n+1),C*ε*Real.exp (-α*(min r (n-r):ℕ)) := sum_le_sum (fun r hr => point r hr)
    _ ≤ C*ε*L := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (two_face_weight_sum ha n) (by positivity)
    _ ≤ _ := by linarith only [hε,show (1+C*L)*ε=ε+C*ε*L by ring]

end
end SlabHeat3D
