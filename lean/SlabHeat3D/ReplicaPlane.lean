import SlabHeat3D.ReplicaQuadratic
namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private def bondWeight (a : Fin (n+1) → ℝ) (i j : Site n M) := (a i.1+a j.1)/2

private theorem layer_as_edges (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (q : Field n M) :
    layerPotential ν g ε a q=(∑ i,a i.1*(ν^2*q i^2/2+ε*q i^4/4))+
      ∑ e : SlabEdge n M,g/2*(bondWeight a (edgeStart e) (edgeFinish e)*(edgeDifference q e)^2) := by
  simp only [←Finset.mul_sum,edgeDifference]
  rw [actual_edge_sum (fun i j => bondWeight a i j*(q j-q i)^2)]
  dsimp only [layerPotential,springSum,bondWeight]
  congr 2
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl; intro i _; ring

/-- Exact two-sample difference of the weighted potential at the original
measuring plane. All quadratic bond contributions are in its derivative
at the midpoint. -/
theorem original_plane_replica_difference (ν g ε : ℝ) (j : Fin n) (s r : Field n M) :
    (layerPotential ν g ε (planeWeight j) (s+r)-layerPotential ν g ε (planeWeight j) (s-r))/2=
    (∑ i,(fderiv ℝ (layerPotential ν g ε (planeWeight j)) s (Pi.single i 1)*r i+
      planeWeight j i.1*s i*ε*r i^3)) := by
  let a := planeWeight j
  let V := layerPotential (M:=M) ν g ε a
  have hr : (∑ i,r i • (Pi.single i 1 : Field n M))=r := by
    ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have hlin : (∑ i, fderiv ℝ V s (Pi.single i 1)*r i)=fderiv ℝ V s r := by
    conv_rhs => rw [←hr]
    simp only [map_sum,map_smul,smul_eq_mul]; apply Finset.sum_congr rfl; intro i _; ring
  have hb := Finset.sum_congr (s₁:=Finset.univ)
    (f:=fun e : SlabEdge n M => g/2*(bondWeight a (edgeStart e) (edgeFinish e)*(edgeDifference (s+r) e)^2)-g/2*(bondWeight a (edgeStart e) (edgeFinish e)*(edgeDifference (s-r) e)^2))
    (g:=fun e => 2*(g*bondWeight a (edgeStart e) (edgeFinish e)*edgeDifference s e*edgeDifference r e))
    rfl (fun e _ => by simp only [edgeDifference,Pi.add_apply,Pi.sub_apply]; ring)
  have hp := Finset.sum_congr (s₁:=Finset.univ)
    (f:=fun i : Site n M => a i.1*(ν^2*(s i+r i)^2/2+ε*(s i+r i)^4/4)-a i.1*(ν^2*(s i-r i)^2/2+ε*(s i-r i)^4/4))
    (g:=fun i => 2*(a i.1*(ν^2*s i*r i+ε*s i^3*r i))+2*(a i.1*s i*ε*r i^3))
    rfl (fun i _ => by ring)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hp hb
  change (layerPotential ν g ε a (s+r)-layerPotential ν g ε a (s-r))/2=∑ i,(_+_)
  rw [Finset.sum_add_distrib,hlin,layerPotential_work_explicit,layer_as_edges,layer_as_edges,
    ←actual_edge_sum (fun i l => g*((a i.1+a l.1)/2)*(s l-s i)*(r l-r i))]
  simp only [Pi.add_apply,Pi.sub_apply]
  simp only [bondWeight,edgeDifference,Pi.add_apply,Pi.sub_apply,←Finset.mul_sum] at hb ⊢
  linarith only [hp,hb]

/-- Conditional squared plane-potential difference controlled by its actual
midpoint derivatives. The partition is that of the true replicated Gibbs
weight and the prefactor is independent of the slab and the plane. -/
theorem original_plane_replica_bound {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hε1 : ε≤1) (j : Fin n) (s : Field n M) :
    let V := layerPotential (M:=M) ν g ε (planeWeight j)
    (∫ r : Field n M,((V (s+r)-V (s-r))/2)^2*replicaWeight ν g ε s r) ≤
      (((ν^2+3/(2*ν^2))/2)*replicaPartition ν g ε s)*
      ∑ i,(|fderiv ℝ V s (Pi.single i 1)/ν^2|+|planeWeight j i.1*s i|)^2 := by
  let V := layerPotential (M:=M) ν g ε (planeWeight j)
  let u := fun i => fderiv ℝ V s (Pi.single i 1)/ν^2
  have h := original_replica_quadratic_bound hν hg hε hε1 s u (fun i => planeWeight j i.1*s i)
  have hn : ν^2≠0 := (sq_pos_of_pos hν).ne'
  dsimp only
  simp_rw [original_plane_replica_difference]
  simpa only [u,V,div_mul_cancel₀ _ hn] using h

end
end SlabHeat3D
