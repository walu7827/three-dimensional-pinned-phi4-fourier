import SlabHeat3D.M4VI
import SlabHeat3D.M4GrV
import SlabHeat3D.M4ReadOneTen
/-!
# M4: the harmonic propagation of a tensor is a product over its slots

growing.tex uses $U(t)^{\otimes j}$ for $e^{t\mathsf C_j}$ (le:gr-coarse:
"$e^{-s_it/n}U(t)^{\otimes j_i}$"). `genFlow` applies a one-leg matrix on each slot;
`exp_legs`: $e^{\tau\sum_{r\in S}M_r}$ is $e^{\tau M}$ on the slots of $S$, `exp_cSum` on all slots.
-/

namespace SlabHeat3D.Tensor
open Finset Function FiniteMin
variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}

/-- A one-leg matrix on each slot. -/
def genFlow (Φs : Fin m → Matrix J J ℝ) (X : (Fin m → J) → ℝ) : (Fin m → J) → ℝ := fun t =>
  ∑ s,(∏ k,Φs k (t k) (s k))*X s

omit [Fintype J] [DecidableEq J] in
theorem prod_update_split (Φs : Fin m → Matrix J J ℝ) (r : Fin m) (t s : Fin m → J) (y : J) :
    (∏ k,Φs k (update t r y k) (s k))=Φs r y (s r)*∏ k ∈ univ.erase r,Φs k (t k) (s k) := by
  rw [← mul_prod_erase univ _ (mem_univ r)]
  simp only [update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]

theorem legOp_genFlow (N : Matrix J J ℝ) (r : Fin m) (Φs : Fin m → Matrix J J ℝ) (X : Ten J m) :
    (legOp N r (WithLp.toLp 2 (genFlow Φs X.ofLp))).ofLp=genFlow (update Φs r (N*Φs r)) X.ofLp := by
  funext t
  simp only [legOp_apply,genFlow,prod_update_split,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ r)]
  simp only [update_self,Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have : (∏ k ∈ univ.erase r,update Φs r (N*Φs r) k (t k) (s k))=∏ k ∈ univ.erase r,Φs k (t k) (s k) :=
    prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this]; ring

theorem genFlow_one (X : (Fin m → J) → ℝ) : genFlow (fun _ => (1 : Matrix J J ℝ)) X=X := by
  funext t
  simp only [genFlow,Matrix.one_apply]
  rw [sum_eq_single t]
  · simp
  · intro s _ hs
    obtain ⟨k,hk⟩ : ∃ k,t k ≠ s k := by by_contra h; push Not at h; exact hs (funext h).symm
    rw [prod_eq_zero (mem_univ k) (by simp [hk]),zero_mul]
  · simp

/-- **`e^{τ∑_{r∈S}M_r}` is the propagation by `e^{τM}` on the slots of `S`.** -/
theorem exp_legs (M : Matrix J J ℝ) (τ : ℝ) (S : Finset (Fin m)) (X : Ten J m) :
    (NormedSpace.exp (τ • ∑ r ∈ S,legOp M r) X).ofLp=
      genFlow (fun k => if k ∈ S then flowMat M τ else 1) X.ofLp := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [genFlow_one]
  | insert r S hr ih =>
    have c0 : Commute (legOp M r) (∑ l ∈ S,legOp M l) :=
      Commute.sum_right _ _ _ fun l hl => legOp_commute M M (fun e => hr (e ▸ hl))
    have c1 : Commute (τ • legOp M r) (τ • ∑ l ∈ S,legOp M l) :=
      commute_smul_right (commute_smul_left c0 τ) τ
    have rad := NormedSpace.expSeries_radius_eq_top ℝ (Ten J m →L[ℝ] Ten J m)
    rw [sum_insert hr,smul_add,NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1
      (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)) (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)),
      ContinuousLinearMap.mul_apply,exp_legOp]
    have e1 : NormedSpace.exp (τ • ∑ l ∈ S,legOp M l) X=WithLp.toLp 2
        (genFlow (fun k => if k ∈ S then flowMat M τ else 1) X.ofLp) := by
      rw [← ih X]
    rw [e1,legOp_genFlow]
    congr 1
    funext k
    by_cases hk : k=r
    · subst hk; simp [hr]
    · rw [update_of_ne hk]; simp [hk]

/-- **`e^{τ𝖢_m}=U(τ)^{⊗m}`**: `e^{τ∑_rM_r}` acts by `e^{τM}` on every slot. -/
theorem exp_cSum (M : Matrix J J ℝ) (τ : ℝ) (X : Ten J m) :
    (NormedSpace.exp (τ • cSum (j:=m) M) X).ofLp=genFlow (fun _ => flowMat M τ) X.ofLp := by
  have := exp_legs M τ univ X
  simp only [mem_univ,if_true] at this
  exact this
end SlabHeat3D.Tensor
