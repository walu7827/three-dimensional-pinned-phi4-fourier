import SlabHeat3D.HartreeLayers
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- Normal free-end graph Laplacian. Only existing bonds are summed. -/
def freeNormal {R : Type*} [AddCommGroup R] (f : Fin (n+1) → R) (l : Fin (n+1)) :=
  ∑ r : Fin n,((if r.succ=l then f r.succ-f r.castSucc else 0)-
    (if r.castSucc=l then f r.succ-f r.castSucc else 0))

def layerPair (w : Face M → ℝ) (q : Field n M) (r : Fin (n+1)) := ∑ x,w x*q (r,x)

private theorem single_layer_sum (l : Fin (n+1)) (f : I → ℝ) :
    (∑ i : I,if i.1=l then f i else 0)=∑ x : Face M,f (l,x) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]; simp

/-- Exact weak stiffness before choosing a transverse plane wave, with
original transverse multiplicities even at M=1,2. -/
theorem layered_hartree_stiffness (ν g ε : ℝ) (v : Fin (n+1) → ℝ) (w : Face M → ℝ) (q : Field n M) (l : Fin (n+1)) :
    layerPair w (hartreeMatrix ν g ε (fun i : I => v i.1) *ᵥ q) l=
      (ν^2+3*ε*v l)*layerPair w q l+g*(freeNormal (layerPair w q) l+
        ((∑ x : Face M,(w (shiftY x)-w x)*(q (l,shiftY x)-q (l,x)))+
          ∑ x : Face M,(w (shiftZ x)-w x)*(q (l,shiftZ x)-q (l,x)))) := by
  let W := fun i : I => if i.1=l then w i.2 else 0
  let K := hartreeMatrix ν g ε (fun i : I => v i.1)
  have form := hartree_bilinear ν g ε (fun i : I => v i.1) W q
  have lhs : W ⬝ᵥ (K *ᵥ q)=layerPair w (K *ᵥ q) l := by
    unfold dotProduct; simp only [W,ite_mul,zero_mul,single_layer_sum,layerPair]
  have site : (∑ i : I,(ν^2+3*ε*v i.1)*W i*q i)=(ν^2+3*ε*v l)*layerPair w q l := by
    simp only [W,mul_ite,mul_zero,ite_mul,zero_mul,single_layer_sum,layerPair,Finset.mul_sum,mul_assoc]
  have norm (r : Fin n) : (∑ x : Face M,(W (r.succ,x)-W (r.castSucc,x))*(q (r.succ,x)-q (r.castSucc,x)))=
      (if r.succ=l then layerPair w q r.succ-layerPair w q r.castSucc else 0)-
        (if r.castSucc=l then layerPair w q r.succ-layerPair w q r.castSucc else 0) := by
    by_cases a : r.succ=l <;> by_cases b : r.castSucc=l <;>
      simp [W,a,b,layerPair,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]; ring
  have xy (e : Face M → Face M) :
      (∑ i : I,(W (i.1,e i.2)-W i)*(q (i.1,e i.2)-q i))=
        ∑ x : Face M,(w (e x)-w x)*(q (l,e x)-q (l,x)) := by
    have id (i : I) : (W (i.1,e i.2)-W i)*(q (i.1,e i.2)-q i)=
        if i.1=l then (w (e i.2)-w i.2)*(q (i.1,e i.2)-q i) else 0 := by
      by_cases h : i.1=l <;> simp [W,h]
    simp only [id,single_layer_sum]
  have edges : (slabIncidence *ᵥ W) ⬝ᵥ (slabIncidence *ᵥ q)=freeNormal (layerPair w q) l+
      ((∑ x : Face M,(w (shiftY x)-w x)*(q (l,shiftY x)-q (l,x)))+∑ x : Face M,(w (shiftZ x)-w x)*(q (l,shiftZ x)-q (l,x))) := by
    unfold dotProduct; simp only [slab_incidence_apply,Fintype.sum_sum_type,slabBondEnds]
    rw [Fintype.sum_prod_type (f:=fun r : Fin n × Face M => (W (r.1.succ,r.2)-W (r.1.castSucc,r.2))*(q (r.1.succ,r.2)-q (r.1.castSucc,r.2)))]
    simp_rw [norm]; rw [xy shiftY,xy shiftZ]; rfl
  change W ⬝ᵥ (K *ᵥ q)=_ at form
  rw [lhs,site,edges] at form
  exact form

end
end SlabHeat3D
