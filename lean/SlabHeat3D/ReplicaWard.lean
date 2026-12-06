import SlabHeat3D.ReplicaIntegration
namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def replicaMoment (ν g ε : ℝ) (s : Field n M) (i j : Site n M) (k l : ℕ) :=
  ∫ r : Field n M,(r i^k*r j^l)*replicaWeight ν g ε s r

private theorem replica_shift_differential (ν g ε : ℝ) (s r : Field n M) :
    fderiv ℝ (replicaWeight ν g ε s) r (fun _ => 1)=
      -replicaWeight ν g ε s r*(2*∑ j,((ν^2+3*ε*(s j)^2)*r j+ε*r j^3)) := by
  let v : Field n M := fun _ => 1
  let γ := fun t : ℝ => r+t • v
  have hγ : HasDerivAt γ v 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add r)
  have hcoord (i : Site n M) : HasDerivAt (fun t => γ t i) 1 0 := (ContinuousLinearMap.proj i : Field n M →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hs (i : Site n M) : HasDerivAt (fun t => (ν^2+3*ε*s i^2)*(γ t i)^2+ε/2*(γ t i)^4)
      (2*((ν^2+3*ε*s i^2)*r i+ε*r i^3)) 0 := by
    convert (((hcoord i).pow 2).const_mul (ν^2+3*ε*s i^2)).add (((hcoord i).pow 4).const_mul (ε/2)) using 1
    dsimp [γ]; ring
  have he (e : SlabEdge n M) : HasDerivAt (fun t => g*(edgeDifference (γ t) e)^2) 0 0 := by
    convert hasDerivAt_const (0:ℝ) (g*(edgeDifference r e)^2) using 1
    funext t; simp [edgeDifference,γ,v]
  have ht := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hs i)).add (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _ => he e))
  have ht' : HasDerivAt (fun t => replicaPotential ν g ε s (γ t)) (2*∑ j,((ν^2+3*ε*s j^2)*r j+ε*r j^3)) 0 := by
    simpa only [replicaPotential,Finset.sum_const_zero,add_zero,←Finset.mul_sum] using ht
  have hw : Differentiable ℝ (replicaWeight ν g ε s) := by unfold replicaWeight replicaPotential edgeDifference; fun_prop
  have hw' := (hw (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h := hw'.unique ht'.neg.exp
  simpa [γ,v,replicaWeight] using h

/-- The direction shifting every difference coordinate at once leaves all
bonds unchanged. Its exact integrated identity has no volume multiplier. -/
theorem replica_power_ward {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (s : Field n M) (i : Site n M) (k : ℕ) :
    2*(∑ j,((ν^2+3*ε*s j^2)*replicaMoment ν g ε s i j (k+1) 1+ε*replicaMoment ν g ε s i j (k+1) 3))=
      ((k:ℝ)+1)*replicaMoment ν g ε s i i k 0 := by
  let W := replicaWeight ν g ε s
  let v : Field n M := fun _ => 1
  let P := fun (a : ℕ) (r : Field n M) => r i^a
  let A := fun j => ν^2+3*ε*(s j)^2
  let F := fun (j : Site n M) (l : ℕ) (r : Field n M) => (P (k+1) r*r j^l)*W r
  let B := fun (j : Site n M) (r : Field n M) => A j*F j 1 r+ε*F j 3 r
  have hF (j l) : Integrable (F j l) := replica_two_powers_integrable hν hg hε s i j (k+1) l
  have hb (j) : Integrable (B j) := ((hF j 1).const_mul (A j)).add ((hF j 3).const_mul ε)
  have hp (a) : Integrable (fun r => W r*P a r) := by
    simpa [W,P,mul_comm] using replica_two_powers_integrable hν hg hε s i i a 0
  have hsum := integrable_finset_sum Finset.univ fun j _ => hb j
  have dw (r) : fderiv ℝ W r v*P (k+1) r = -2*(∑ j,B j r) := by
    rw [show fderiv ℝ W r v=_ from replica_shift_differential ν g ε s r]
    dsimp only [B,F,A,W,P]; simp only [pow_one,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]
    repeat' apply congrArg₂ (·+·)
    all_goals apply Finset.sum_congr rfl; intro j _; ring
  have dp (r) : fderiv ℝ (P (k+1)) r v = ((k:ℝ)+1)*P k r := by
    let L := (ContinuousLinearMap.proj i : Field n M →L[ℝ] ℝ)
    rw [show P (k+1)=fun r => (L r)^(k+1) from rfl,(L.hasFDerivAt.pow (k+1)).fderiv]; simp [L,v,P]
  have h1 : Integrable (fun r => fderiv ℝ W r v*P (k+1) r) := (hsum.const_mul (-2)).congr (ae_of_all _ (fun r => (dw r).symm))
  have dx (r) : W r*fderiv ℝ (P (k+1)) r v=((k:ℝ)+1)*(W r*P k r) := by rw [dp]; ring
  have h2 : Integrable (fun r => W r*fderiv ℝ (P (k+1)) r v) := ((hp k).const_mul _).congr (ae_of_all _ (fun r => (dx r).symm))
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 (hp (k+1))
    (fun r _ => by change DifferentiableAt ℝ (replicaWeight ν g ε s) r; unfold replicaWeight replicaPotential edgeDifference; fun_prop) (fun r _ => by dsimp [P]; fun_prop)
  simp_rw [dx,dw] at eq; rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _ => hb j)] at eq
  have hB (j) : (∫ r,B j r)= A j*replicaMoment ν g ε s i j (k+1) 1+ε*replicaMoment ν g ε s i j (k+1) 3 := by
    unfold B; rw [integral_add ((hF j 1).const_mul _) ((hF j 3).const_mul _),integral_const_mul,integral_const_mul]; rfl
  simp_rw [hB] at eq
  have hm : (∫ r,W r*P k r)=replicaMoment ν g ε s i i k 0 := by simp [replicaMoment,W,P,mul_comm]
  rw [hm] at eq
  change 2*(∑ j,(A j*replicaMoment ν g ε s i j (k+1) 1+ε*replicaMoment ν g ε s i j (k+1) 3))=_
  linarith only [eq]

end
end SlabHeat3D
