import SlabHeat3D.FourthHarmonicDissipation

/-! # M3, Lemma le:fibre: face bands of a two-leg approximate null vector

Paper (proof of Lemma le:fibre): "The hypothesis gives, at each fixed
time, a vanishing two-leg loss, and the single-leg loss is controlled by
it; the layer-by-layer argument of Lemma le:face-band then gives the
face-band statement." And (proof of Lemma le:face-band): "the momentum
block of `C^T+C` is `-2Γ` … The momentum and position energy components
of the leg satisfy `p'=H_*^{1/2}z-Γp` and `p''=-H_*p-Γp'`. On the faces …
the normal coupling to the next layer is `-1` and the transverse operator
is bounded, so the second equation propagates this layer by layer."

Two-leg coefficients are matrices `Y` over `J=I⊕I` (energy positions,
momenta); the two-leg generator is `C₂Y=CᵀY+YC` with
`C=[[0,U],[-U,-Γ]]`. First: the loss identity
`⟨Y,C₂Y⟩=-∑_i γ_i(‖Y(p_i,·)‖²+‖Y(·,p_i)‖²)`.
-/

namespace SlabHeat3D
open Matrix Finset
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The two-leg generator `C₂Y=CᵀY+YC`. -/
def twoLeg (U : Matrix I I ℝ) (Y : Matrix J J ℝ) : Matrix J J ℝ :=
  (energyDriftMatrix U)ᵀ*Y+Y*energyDriftMatrix U

/-- The quadratic form of the drift: only friction survives. -/
theorem drift_quadratic {U : Matrix I I ℝ} (hU : Uᵀ=U) (v : J → ℝ) :
    ∑ c,∑ a,v c*energyDriftMatrix U c a*v a=-∑ i,friction i*v (Sum.inr i)^2 := by
  have sym (a c : I) : U c a=U a c := by rw [←transpose_apply U a c,hU]
  simp only [energyDriftMatrix,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,mul_zero,zero_mul,sum_const_zero,zero_add,
    neg_apply,diagonal_apply,mul_neg,neg_mul]
  have cross : ∑ c,∑ a,v (Sum.inl c)*U c a*v (Sum.inr a)=∑ c,∑ a,v (Sum.inr c)*U c a*v (Sum.inl a) := by
    rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by rw [sym]; ring
  have dg (x : I) : ∑ x_1,-((v (Sum.inr x)*if x=x_1 then friction x else 0)*v (Sum.inr x_1))=
      -(friction x*v (Sum.inr x)^2) := by
    rw [sum_neg_distrib]
    simp only [mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,if_true]; ring
  simp only [dg,sum_add_distrib,sum_neg_distrib]
  rw [cross]; ring

/-- **The two-leg loss identity.** -/
theorem twoLeg_loss {U : Matrix I I ℝ} (hU : Uᵀ=U) (Y : Matrix J J ℝ) :
    ∑ a,∑ b,Y a b*twoLeg U Y a b=
      -(∑ i,friction i*∑ b,Y (Sum.inr i) b^2+∑ i,friction i*∑ a,Y a (Sum.inr i)^2) := by
  set C := energyDriftMatrix U
  have h1 : ∑ a,∑ b,Y a b*(Cᵀ*Y) a b=-∑ i,friction i*∑ b,Y (Sum.inr i) b^2 := by
    have e (b : J) := drift_quadratic hU (fun c => Y c b)
    calc ∑ a,∑ b,Y a b*(Cᵀ*Y) a b=∑ b,∑ c,∑ a,Y c b*C c a*Y a b := by
          simp only [mul_apply,transpose_apply,mul_sum]
          rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring
      _ = ∑ b,-∑ i,friction i*Y (Sum.inr i) b^2 := sum_congr rfl fun b _ => e b
      _ = _ := by rw [sum_neg_distrib,sum_comm]; simp only [mul_sum]
  have h2 : ∑ a,∑ b,Y a b*(Y*C) a b=-∑ i,friction i*∑ a,Y a (Sum.inr i)^2 := by
    have e (a : J) := drift_quadratic hU (fun c => Y a c)
    calc ∑ a,∑ b,Y a b*(Y*C) a b=∑ a,∑ c,∑ b,Y a c*C c b*Y a b := by
          simp only [mul_apply,mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring
      _ = ∑ a,-∑ i,friction i*Y a (Sum.inr i)^2 := sum_congr rfl fun a _ => e a
      _ = _ := by rw [sum_neg_distrib,sum_comm]; simp only [mul_sum]
  simp only [twoLeg,add_apply,mul_add,sum_add_distrib]
  rw [h1,h2]; ring

/-- **The face momentum rows and columns are controlled by `C₂Y`.** -/
theorem face_rows_le {U : Matrix I I ℝ} (hU : Uᵀ=U) (Y : Matrix J J ℝ) :
    (∑ i,friction i*∑ b,Y (Sum.inr i) b^2+∑ i,friction i*∑ a,Y a (Sum.inr i)^2)^2 ≤
      (∑ a,∑ b,Y a b^2)*(∑ a,∑ b,twoLeg U Y a b^2) := by
  rw [←neg_sq,←twoLeg_loss hU]
  have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (J × J)) (fun x => Y x.1 x.2)
    (fun x => twoLeg U Y x.1 x.2)
  simpa only [Fintype.sum_prod_type] using this

/-- Position and momentum rows of a two-leg coefficient. -/
def zRows (Y : Matrix J J ℝ) : Matrix I J ℝ := fun i b => Y (Sum.inl i) b
def pRows (Y : Matrix J J ℝ) : Matrix I J ℝ := fun i b => Y (Sum.inr i) b

theorem zRows_twoLeg {U : Matrix I I ℝ} (hU : Uᵀ=U) (Y : Matrix J J ℝ) :
    zRows (twoLeg U Y)=-(U*pRows Y)+zRows Y*energyDriftMatrix U := by
  have sym (a c : I) : U c a=U a c := by rw [←transpose_apply U a c,hU]
  ext i b
  simp only [zRows,pRows,twoLeg,add_apply,mul_apply,transpose_apply,energyDriftMatrix,
    Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₁,zero_apply,zero_mul,sum_const_zero,
    zero_add,neg_apply,neg_mul,sum_neg_distrib]
  rw [show (∑ x,U x i*Y (Sum.inr x) b)=∑ x,U i x*Y (Sum.inr x) b from
    sum_congr rfl fun x _ => by rw [sym]]

theorem pRows_twoLeg {U : Matrix I I ℝ} (hU : Uᵀ=U) (Y : Matrix J J ℝ) :
    pRows (twoLeg U Y)=U*zRows Y-diagonal friction*pRows Y+pRows Y*energyDriftMatrix U := by
  have sym (a c : I) : U c a=U a c := by rw [←transpose_apply U a c,hU]
  ext i b
  simp only [zRows,pRows,twoLeg,add_apply,sub_apply,mul_apply,transpose_apply,energyDriftMatrix,
    Fintype.sum_sum_type,fromBlocks_apply₁₂,fromBlocks_apply₂₂,neg_apply,diagonal_apply,
    neg_mul,sum_neg_distrib,ite_mul,zero_mul,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
  rw [show (∑ x,U x i*Y (Sum.inl x) b)=∑ x,U i x*Y (Sum.inl x) b from
    sum_congr rfl fun x _ => by rw [sym]]
  ring

/-- **The second-order equation** `p''=-Hp-Γp'` for the momentum rows:
`U²Y_p=R_pC+ΓY_pC-Y_pC²-UR_z` with `R=C₂Y`. -/
theorem momentum_second {U : Matrix I I ℝ} (hU : Uᵀ=U) (Y : Matrix J J ℝ) :
    U*(U*pRows Y)=(pRows (twoLeg U Y)*energyDriftMatrix U+
      diagonal friction*(pRows Y*energyDriftMatrix U))-
      (pRows Y*energyDriftMatrix U)*energyDriftMatrix U-U*zRows (twoLeg U Y) := by
  rw [zRows_twoLeg hU,pRows_twoLeg hU]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_neg,Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

end
end SlabHeat3D
