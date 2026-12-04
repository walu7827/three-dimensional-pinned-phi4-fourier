import SlabHeat3D.FaceHeat
import SlabHeat3D.QuarticHessian
/-! Storage at an actual measuring plane. The symmetric ownership of a normal
bond and the exact cancellation of all within-layer fluxes fix the sign. -/
namespace SlabHeat3D
open Set MeasureTheory
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Signed ownership after subtracting half the total energy from all layers
through plane j. -/
def planeWeight (j : Fin n) (i : Fin (n+1)) : ℝ := if i.val≤j.val then 1/2 else -(1/2)

def layerPotential (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (q : Field n M) : ℝ :=
  (∑ i, a i.1*(ν^2*q i^2/2+ε*q i^4/4)) +
  g/2*((∑ k : Fin n, ∑ b : Face M, ((a k.castSucc+a k.succ)/2)*(q (k.succ,b)-q (k.castSucc,b))^2) +
    ∑ i : Site n M,a i.1*((q (i.1,shiftY i.2)-q i)^2+(q (i.1,shiftZ i.2)-q i)^2))

def planeStorage (ν g ε : ℝ) (j : Fin n) (x : Phase n M) :=
  (∑ i,planeWeight j i.1*(x.2 i^2/2))+layerPotential ν g ε (planeWeight j) x.1

theorem layerPotential_one (ν g ε : ℝ) :
    layerPotential (n:=n) (M:=M) ν g ε (fun _ => 1)=potential ν g ε := by
  funext q; simp [layerPotential,potential]

private def edgeWork (q w : Field n M) (i j : Site n M) := 2*(q j-q i)*(w j-w i)
private def pinWork (ν ε q w : ℝ) := ν^2*q*w+ε*q^3*w
private def layerWork (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (q w : Field n M) :=
  (∑ i, a i.1*pinWork ν ε (q i) (w i)) +
  g/2*((∑ k : Fin n, ∑ b : Face M, ((a k.castSucc+a k.succ)/2)*edgeWork q w (k.castSucc,b) (k.succ,b)) +
    ∑ i : Site n M,a i.1*(edgeWork q w i (i.1,shiftY i.2)+edgeWork q w i (i.1,shiftZ i.2)))

private theorem layer_direction (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (q w : Field n M) :
    fderiv ℝ (layerPotential ν g ε a) q w=layerWork ν g ε a q w := by
  let γ := fun t : ℝ => q+t • w
  have hd : HasDerivAt γ w 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q)
  have hs (i : Site n M) : HasDerivAt (fun t => γ t i) (w i) 0 := (ContinuousLinearMap.proj i : Field n M →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hp (i : Site n M) : HasDerivAt (fun t => ν^2*(γ t i)^2/2+ε*(γ t i)^4/4) (pinWork ν ε (q i) (w i)) 0 := by
    convert ((((hs i).pow 2).const_mul (ν^2)).div_const 2).add ((((hs i).pow 4).const_mul ε).div_const 4) using 1
    simp [γ,pinWork]; ring
  have he (i j : Site n M) : HasDerivAt (fun t => (γ t j-γ t i)^2) (edgeWork q w i j) 0 := by
    convert ((hs j).sub (hs i)).pow 2 using 1; simp [γ,edgeWork]
  have hn (k : Fin n) := HasDerivAt.fun_sum (u:=Finset.univ) (fun (b : Face M) _ => (he (k.castSucc,b) (k.succ,b)).const_mul ((a k.castSucc+a k.succ)/2))
  have ht := HasDerivAt.fun_sum (u:=Finset.univ) (fun (i : Site n M) _ => ((he i (i.1,shiftY i.2)).add (he i (i.1,shiftZ i.2))).const_mul (a i.1))
  have hv := (HasDerivAt.fun_sum (u:=Finset.univ) (fun (i : Site n M) _ => (hp i).const_mul (a i.1))).add
    (((HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => hn k)).add ht).const_mul (g/2))
  have hh : Differentiable ℝ (layerPotential (n:=n) (M:=M) ν g ε a) := by unfold layerPotential; fun_prop
  simpa only [γ,zero_smul,add_zero] using (((hh (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd).unique hv)

/-- For the original potential, weighted mechanical work and the work of
the weighted potential differ by the signed current through j alone. -/
theorem plane_potential_current (ν g ε : ℝ) (j : Fin n) (q p : Field n M) :
    fderiv ℝ (layerPotential ν g ε (planeWeight j)) q p -
    fderiv ℝ (potential ν g ε) q (fun i => planeWeight j i.1*p i) = -sectionCurrent g q p j := by
  let a := planeWeight j
  let v : Field n M := fun i => a i.1*p i
  let b := fun (k : Fin n) (f : Face M) => (p (k.castSucc,f)+p (k.succ,f))*(q (k.succ,f)-q (k.castSucc,f))
  have hs (i : Site n M) : a i.1*pinWork ν ε (q i) (p i)=pinWork ν ε (q i) (v i) := by dsimp [pinWork,v]; ring
  have ht (i : Site n M) (f : Face M) : a i.1*edgeWork q p i (i.1,f)=edgeWork q v i (i.1,f) := by dsimp [edgeWork,v]; ring
  have htr (i : Site n M) : a i.1*(edgeWork q p i (i.1,shiftY i.2)+edgeWork q p i (i.1,shiftZ i.2))=
      edgeWork q v i (i.1,shiftY i.2)+edgeWork q v i (i.1,shiftZ i.2) := by rw [mul_add,ht,ht]
  have hn (k : Fin n) (f : Face M) : ((a k.castSucc+a k.succ)/2)*edgeWork q p (k.castSucc,f) (k.succ,f) -
      edgeWork q v (k.castSucc,f) (k.succ,f) = if k=j then b k f else 0 := by
    have eq : ((a k.castSucc+a k.succ)/2)*edgeWork q p (k.castSucc,f) (k.succ,f) -
        edgeWork q v (k.castSucc,f) (k.succ,f)=(a k.castSucc-a k.succ)*b k f := by dsimp [edgeWork,v,b]; ring
    rw [eq]; by_cases hk : k=j
    · subst k; norm_num [a,planeWeight]
    · have hk' : k.val≠j.val := fun e => hk (Fin.ext e)
      have he : a k.castSucc=a k.succ := by
        dsimp [a,planeWeight]; split_ifs <;> first | rfl | omega
      simp [hk,he]
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (k : Fin n) _ => Finset.sum_congr (s₁:=Finset.univ) rfl (fun (f : Face M) _ => hn k f))
  simp only [Finset.sum_sub_distrib] at hsum
  have rhs : (∑ k : Fin n,∑ f : Face M, if k=j then b k f else 0) = ∑ f,b j f := by
    calc
      _ = ∑ k : Fin n, if k=j then ∑ f,b k f else 0 := by
        apply Finset.sum_congr rfl; intro k _; by_cases hk : k=j <;> simp [hk]
      _ = _ := by simp
  rw [rhs] at hsum
  rw [←layerPotential_one (n:=n) (M:=M) ν g ε,layer_direction,layer_direction]
  change layerWork ν g ε a q p-layerWork ν g ε (fun _ => 1) q v=_
  simp only [layerWork,one_mul,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0),hs,htr]
  have hj : sectionCurrent g q p j=(-g/2)*∑ f,b j f := by
    unfold sectionCurrent; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; dsimp only [b]; ring
  rw [hj]; linear_combination (g/2)*hsum


/-- Work of the true potential along an arbitrary position direction,
expanded with every free and periodic bond at its original multiplicity. -/
theorem potential_direction_explicit (ν g ε : ℝ) (q w : Field n M) :
    fderiv ℝ (potential ν g ε) q w =
      (∑ i,(ν^2*q i*w i+ε*q i^3*w i))+
      g*((∑ k : Fin n,∑ f : Face M,(q (k.succ,f)-q (k.castSucc,f))*(w (k.succ,f)-w (k.castSucc,f)))+
        ∑ i : Site n M,((q (i.1,shiftY i.2)-q i)*(w (i.1,shiftY i.2)-w i)+(q (i.1,shiftZ i.2)-q i)*(w (i.1,shiftZ i.2)-w i))) := by
  rw [←layerPotential_one (n:=n) (M:=M) ν g ε,layer_direction]
  simp only [layerWork,pinWork,edgeWork,one_mul,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0)]
  simp_rw [mul_assoc,←mul_add,←Finset.mul_sum]; ring



/-- Sum over all undirected spring records with the multiplicities of the
Hamiltonian (one forward edge per transverse direction and site). -/
def springSum (F : Site n M → Site n M → ℝ) :=
  (∑ k : Fin n, ∑ b : Face M,F (k.castSucc,b) (k.succ,b))+
    ∑ i : Site n M,(F i (i.1,shiftY i.2)+F i (i.1,shiftZ i.2))

theorem layerPotential_work_explicit (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (q w : Field n M) :
    fderiv ℝ (layerPotential ν g ε a) q w =
      (∑ i,a i.1*(ν^2*q i*w i+ε*q i^3*w i))+
      springSum (fun i j => g*((a i.1+a j.1)/2)*(q j-q i)*(w j-w i)) := by
  rw [layer_direction]; dsimp only [layerWork,pinWork,edgeWork,springSum]
  congr 1
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  repeat' apply congrArg₂ (·+·)
  all_goals apply Finset.sum_congr rfl; intro i _; try (apply Finset.sum_congr rfl; intro b _)
  all_goals ring


end
end SlabHeat3D
