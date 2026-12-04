import SlabHeat3D.ReplicaSlab
namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def replicaWeight (ν g ε : ℝ) (s r : Field n M) := Real.exp (-replicaPotential ν g ε s r)

theorem replicaWeight_continuous (ν g ε : ℝ) (s : Field n M) : Continuous (replicaWeight ν g ε s) := by
  unfold replicaWeight replicaPotential; dsimp only [edgeDifference]; fun_prop

/-- Every coordinate monomial is genuinely integrable against the actual
fixed-midpoint Boltzmann weight. No cutoff or moment assumption. -/
theorem replica_monomial_integrable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (s : Field n M) (d : Site n M → ℕ) :
    Integrable (fun r : Field n M => (∏ i,r i^(d i))*replicaWeight ν g ε s r) := by
  have hG (i : Site n M) : Integrable (fun y : ℝ => y^(d i)*Real.exp (-(ν^2)*y^2)) := by
    simpa only [Real.rpow_natCast] using (integrable_rpow_mul_exp_neg_mul_sq (sq_pos_of_pos hν) (s:=(d i:ℝ)) (by linarith only [Nat.cast_nonneg (d i) (α:=ℝ)]))
  have H := (Integrable.fintype_prod (μ:=fun _ => volume) hG).norm
  apply H.mono' (((continuous_finset_prod _ (fun i _ => (continuous_apply i).pow _)).mul (replicaWeight_continuous ν g ε s)).aestronglyMeasurable)
  apply ae_of_all; intro r
  have hn : (∑ i,ν^2*(r i)^2)≤replicaPotential ν g ε s r := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun i => (ν^2+3*ε*(s i)^2)*r i^2+ε/2*r i^4) (fun i _ => ?_)).trans
    · apply le_add_of_nonneg_right; apply Finset.sum_nonneg; intro e _; exact mul_nonneg hg (sq_nonneg _)
    · nlinarith only [mul_nonneg (mul_nonneg hε (sq_nonneg (s i))) (sq_nonneg (r i)),mul_nonneg hε (show 0≤r i^4 by positivity)]
  change ‖(∏ i,r i^(d i))*replicaWeight ν g ε s r‖ ≤ ‖∏ i,(r i^d i*Real.exp (-(ν^2)*r i^2))‖
  rw [Finset.prod_mul_distrib,←Real.exp_sum,norm_mul,norm_mul,Real.norm_eq_abs (replicaWeight _ _ _ _ _),Real.norm_eq_abs (Real.exp _),abs_of_pos (show 0<replicaWeight ν g ε s r from Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul,Finset.sum_neg_distrib] using neg_le_neg hn

theorem replica_two_powers_integrable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (s : Field n M) (i j : Site n M) (k l : ℕ) :
    Integrable (fun r : Field n M => (r i^k*r j^l)*replicaWeight ν g ε s r) := by
  let d := fun a : Site n M => (if a=i then k else 0)+(if a=j then l else 0)
  have he (r : Field n M) : (∏ a,r a^(d a))=r i^k*r j^l := by
    simp only [d,pow_add,Finset.prod_mul_distrib]
    congr 1 <;> simp
  exact (replica_monomial_integrable hν hg hε s d).congr (ae_of_all _ (fun r => by dsimp only; rw [he]))

theorem signedField_volume (t : Site n M → ℤˣ) :
    MeasurePreserving (signedField t) volume volume := by
  apply measurePreserving_pi (fun _ => (volume : Measure ℝ)) (fun _ => (volume : Measure ℝ))
  intro i; change MeasurePreserving (fun y : ℝ => replicaSpin t i*y) volume volume
  rcases Int.units_eq_one_or (t i) with h|h
  · simpa [signedField,replicaSpin,h] using (MeasurePreserving.id (volume : Measure ℝ))
  · simpa [signedField,replicaSpin,h] using (Measure.measurePreserving_neg (volume : Measure ℝ))

omit [NeZero M] in
private theorem spin_pow_odd (t : Site n M → ℤˣ) (i : Site n M) (k : ℕ) :
    replicaSpin t i^(2*k+1)=replicaSpin t i := by rw [pow_succ,pow_mul,replica_spin_sq,one_pow,one_mul]

/-- Integrating the sign sum gives a nonnegative, finite odd-pair moment
for the replicated Gibbs weight, at each fixed midpoint. -/
theorem original_replica_odd_pair {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (s : Field n M) (i j : Site n M) (k l : ℕ) :
    0≤∫ r : Field n M,(r i^(2*k+1)*r j^(2*l+1))*replicaWeight ν g ε s r := by
  let f := fun r : Field n M => (r i^(2*k+1)*r j^(2*l+1))*replicaWeight ν g ε s r
  have hi : Integrable f := replica_two_powers_integrable hν hg hε s i j _ _
  have hsum (r : Field n M) : 0≤∑ t : Site n M → ℤˣ, f (signedField t r) := by
    let ρ : Field n M := fun i => |r i|
    let u : Site n M → ℤˣ := fun i => if 0≤r i then 1 else -1
    have hu (i) : replicaSpin u i*ρ i=r i := by
      by_cases h : 0≤r i
      · simp [u,ρ,replicaSpin,h,abs_of_nonneg h]
      · simp [u,ρ,replicaSpin,h,abs_of_neg (lt_of_not_ge h)]
    have hh (t : Site n M → ℤˣ) : signedField (t*u) ρ=signedField t r := by
      funext i; change replicaSpin (t*u) i*ρ i=replicaSpin t i*r i
      rw [←hu i]; simp [replicaSpin,mul_assoc]
    have h := original_replica_sign_nonneg ν ε hg s ρ (fun i => abs_nonneg _) i j
    have hρ : 0≤ρ i^(2*k+1)*ρ j^(2*l+1) := mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)
    apply le_trans (mul_nonneg hρ h) (le_of_eq ?_)
    rw [Finset.mul_sum]
    calc
      _=∑ t : Site n M → ℤˣ, f (signedField t ρ) := by
        apply Finset.sum_congr rfl; intro t _
        change _=((replicaSpin t i*ρ i)^(2*k+1)*(replicaSpin t j*ρ j)^(2*l+1))*_
        rw [mul_pow,mul_pow,spin_pow_odd,spin_pow_odd]; dsimp only [replicaWeight,f]; ring
      _=∑ t : Site n M → ℤˣ, f (signedField t r) := by
        rw [←Equiv.sum_comp (Equiv.mulRight u) (fun t => f (signedField t ρ))]
        change (∑ t : Site n M → ℤˣ, f (signedField (t*u) ρ))=_
        simp_rw [hh]
  have hpos : 0 ≤ ∫ r : Field n M,∑ t : Site n M → ℤˣ, f (signedField t r) := integral_nonneg (fun r => hsum r)
  have Hint (t : Site n M → ℤˣ) : Integrable (fun r => f (signedField t r)) := (signedField_volume t).integrable_comp_of_integrable hi
  rw [integral_finset_sum _ (fun t _ => Hint t)] at hpos
  have he (t : Site n M → ℤˣ) : (∫ r, f (signedField t r))=∫ r,f r := by
    have hp := signedField_volume t
    have hm : AEStronglyMeasurable f (Measure.map (signedField t) volume) := by rw [hp.map_eq]; exact hi.aestronglyMeasurable
    rw [←integral_map hp.measurable.aemeasurable hm,hp.map_eq]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by exact_mod_cast Fintype.card_pos)

end
end SlabHeat3D
