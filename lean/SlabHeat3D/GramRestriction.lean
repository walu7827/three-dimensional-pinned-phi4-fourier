import SlabHeat3D.PrincipalGramInverse
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X Z W : Type*} [Fintype X] [Fintype Z] [Fintype W]

/-- Restrict the rows and columns of the full R21 estimate without
a dimension factor. Extend the input by zero on the missing columns. -/
theorem gram_restrict_bound (A : X → X → ℝ) {D : ℝ} (ha : ArrayOperatorBound A D)
    (p : Z ↪ X) (q : W ↪ X) (y : W → ℂ) :
    (∑ a,‖∑ d,(A (p a) (q d):ℂ)*y d‖^2)≤D^2*∑ d,‖y d‖^2 := by
  classical
  let x := fun i => ∑ d,if q d=i then y d else 0
  have f (d : W) : x (q d)=y d := by simp [x,q.injective.eq_iff]
  have z (i : X) (hi : i ∉ univ.map q) : x i=0 := by
    apply sum_eq_zero
    intro d hd
    exact if_neg (fun e => hi (mem_map.mpr ⟨d,hd,e⟩))
  have norm : (∑ i,‖x i‖^2)=∑ d,‖y d‖^2 := by
    rw [←sum_subset (subset_univ (univ.map q)) (fun i _ hi => by simp [z i hi]),sum_map]
    simp_rw [f]
  have row (a : Z) : (∑ i,(A (p a) i:ℂ)*x i)=∑ d,(A (p a) (q d):ℂ)*y d := by
    rw [←sum_subset (subset_univ (univ.map q)) (fun i _ hi => by simp [z i hi]),sum_map]
    simp_rw [f]
  have b := array_bound_complex ha x
  rw [norm] at b
  refine le_trans ?_ b
  simp_rw [←row]
  rw [←sum_map (s:=univ) (e:=p) (f:=fun a => ‖∑ i,(A a i:ℂ)*x i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Retain all degrees up to L in a larger Gram. -/
def principalRows (X : Type*) {L k : ℕ} (h : L≤k) : DegreeIndex X L ↪ DegreeIndex X k where
  toFun a := ⟨⟨a.1.val,by have := a.1.isLt; omega⟩,a.2⟩
  inj' := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    have v : i=j := Fin.ext (congrArg (fun a : DegreeIndex X k => a.1.val) e)
    subst j
    exact congrArg (Sigma.mk i) (Sigma.mk.inj_iff.mp e).2.eq

def topColumns (X : Type*) (k : ℕ) : (Fin k → X) ↪ DegreeIndex X k where
  toFun d := ⟨Fin.last k,d⟩
  inj' := fun _ _ e => (Sigma.mk.inj_iff.mp e).2.eq

end
end SlabHeat3D
