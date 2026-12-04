import SlabHeat3D.StorageGradient
import Mathlib.Algebra.Ring.Int.Units
namespace SlabHeat3D
open scoped BigOperators
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I]

def replicaSpin (s : I → ℤˣ) (i : I) : ℝ := (s i : ℤ)

private def signWord (s : I → ℤˣ) (w : List I) : ℝ := (w.map (replicaSpin s)).prod

omit [Fintype I] [DecidableEq I] in
private theorem signWord_mul (s t : I → ℤˣ) (w : List I) :
    signWord (s*t) w=signWord s w*signWord t w := by
  induction w with
  | nil => simp [signWord]
  | cons i w ih =>
    simp only [signWord,List.map_cons,List.prod_cons] at ih ⊢
    simp only [replicaSpin,Pi.mul_apply,Units.val_mul,Int.cast_mul] at ih ⊢
    rw [ih]; ring

private theorem signWord_sum_nonneg (w : List I) : 0≤∑ s : I → ℤˣ,signWord s w := by
  classical
  by_cases h : ∀ s : I → ℤˣ, signWord s w=1
  · simp [h]
  · push Not at h
    obtain ⟨t,ht⟩ := h
    have he := Equiv.sum_comp (Equiv.mulLeft t) (fun s => signWord s w)
    change ∑ s : I → ℤˣ,signWord (t*s) w=∑ s : I → ℤˣ,signWord s w at he
    simp_rw [signWord_mul,←Finset.mul_sum] at he
    have hzero : (signWord t w-1)*(∑ s : I → ℤˣ, signWord s w)=0 := by linarith only [he]
    exact le_of_eq ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht)).symm

omit [Fintype I] [DecidableEq I] in
private theorem spin_pair_exp (s : I → ℤˣ) (i j : I) (J : ℝ) :
    Real.exp (J*(replicaSpin s i*replicaSpin s j)) =
      Real.cosh J+(replicaSpin s i*replicaSpin s j)*Real.sinh J := by
  rcases Int.units_eq_one_or (s i) with hi|hi <;> rcases Int.units_eq_one_or (s j) with hj|hj <;>
    simp [replicaSpin,hi,hj,←Real.cosh_add_sinh]

/-- Ferromagnetic sign sum used on each orthant of the true replicated slab
density. Edges have nonnegative, individually specified strengths. Loops
and parallel edges are allowed. -/
theorem replica_sign_correlation_nonneg [Fintype E] (a b : E → I) (J : E → ℝ)
    (hJ : ∀ e,0≤J e) (i j : I) :
    0≤∑ s : I → ℤˣ, (replicaSpin s i*replicaSpin s j)*
      Real.exp (∑ e,J e*(replicaSpin s (a e)*replicaSpin s (b e))) := by
  classical
  suffices step : ∀ (D : Finset E) (w : List I),
      0≤∑ s : I → ℤˣ,signWord s w*Real.exp (∑ e ∈ D,J e*(replicaSpin s (a e)*replicaSpin s (b e))) by
    simpa [signWord] using step Finset.univ [i,j]
  intro D
  induction D using Finset.induction_on with
  | empty => intro w; simpa using signWord_sum_nonneg (I:=I) w
  | @insert e D he ih =>
    intro w
    have hc : 0≤Real.cosh (J e) := (Real.cosh_pos _).le
    have hs : 0≤Real.sinh (J e) := by
      rw [Real.sinh_eq]; apply div_nonneg _ (by norm_num)
      apply sub_nonneg.mpr; apply Real.exp_le_exp.mpr; linarith only [hJ e]
    refine le_trans (add_nonneg (mul_nonneg hc (ih w)) (mul_nonneg hs (ih (a e::b e::w)))) ?_
    apply le_of_eq
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_insert he,Real.exp_add,spin_pair_exp]
    simp only [signWord,List.map_cons,List.prod_cons]
    ring

end
end SlabHeat3D
