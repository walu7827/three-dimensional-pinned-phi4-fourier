import SlabHeat3D.M4GrVSlab
import SlabHeat3D.FourthHarmonicDissipation
import SlabHeat3D.HartreeDepthBarrier
import Mathlib.Algebra.Order.Chebyshev

namespace SlabHeat3D
open Finset Matrix
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem hartree_apply (ν g ε : ℝ) (v p : Field n M) (a : Fin (n+1)) (x : Face M) :
    (hartreeMatrix ν g ε v *ᵥ p) (a,x)=(ν^2+3*ε*v (a,x))*p (a,x)+g*(
      (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(p (j.succ,x)-p (j.castSucc,x)))+
      ((p (a,x)-p (a,(x.1-1,x.2)))-(p (a,(x.1+1,x.2))-p (a,x)))+
      ((p (a,x)-p (a,(x.1,x.2-1)))-(p (a,(x.1,x.2+1))-p (a,x)))) := by
  have h := hartree_bilinear ν g ε v (Pi.single (a,x) 1) p
  rw [single_dotProduct,one_mul] at h
  rw [h]
  congr 1
  · simp [Pi.single_apply]
  · congr 1
    simp only [dotProduct,slab_incidence_apply,Fintype.sum_sum_type,slabBondEnds,Pi.single_apply]
    have eY : ∀ i' : I,((i'.1,shiftY i'.2)=(a,x)) ↔ i'=(a,(x.1-1,x.2)) := by
      intro i'; obtain ⟨b,y1,y2⟩ := i'; obtain ⟨x1,x2⟩ := x
      simp only [shiftY,Prod.mk.injEq,eq_sub_iff_add_eq]
    have eZ : ∀ i' : I,((i'.1,shiftZ i'.2)=(a,x)) ↔ i'=(a,(x.1,x.2-1)) := by
      intro i'; obtain ⟨b,y1,y2⟩ := i'; obtain ⟨x1,x2⟩ := x
      simp only [shiftZ,Prod.mk.injEq,eq_sub_iff_add_eq]
    simp_rw [eY,eZ,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
    have hN : ∀ (c : Fin n → Fin (n+1)) (f : Fin n × Face M → ℝ),
        (∑ y : Fin n × Face M,if ((c y.1,y.2):I)=(a,x) then f y else 0)=
          ∑ j : Fin n,if c j=a then f (j,x) else 0 := by
      intro c f
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : c j=a
      · simp only [hj,if_true,Prod.mk.injEq,true_and]
        rw [Finset.sum_ite_eq']; simp
      · simp [hj]
    rw [hN (fun j => j.succ) (fun y => p (y.1.succ,y.2)-p (y.1.castSucc,y.2)),
      hN (fun j => j.castSucc) (fun y => p (y.1.succ,y.2)-p (y.1.castSucc,y.2))]
    obtain ⟨x1,x2⟩ := x
    simp only [shiftY,shiftZ,sub_add_cancel]
    ring

/-- Layer `a` of a field, as a vector over the face. -/
def layerV (q : Field n M) (a : Fin (n+1)) : EuclideanSpace ℝ (Face M) := WithLp.toLp 2 (fun x => q (a,x))

theorem euc_mul_le {X : Type*} [Fintype X] (c q : X → ℝ) {cm : ℝ} (hc : ∀ x,|c x| ≤ cm) :
    ‖(WithLp.toLp 2 (fun x => c x*q x) : EuclideanSpace ℝ X)‖ ≤ cm*‖(WithLp.toLp 2 q : EuclideanSpace ℝ X)‖ := by
  have hcm : ∀ x,0 ≤ cm := fun x => (abs_nonneg _).trans (hc x)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  by_cases hX : IsEmpty X
  · simp [Finset.univ_eq_empty]
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hX
  rw [← Real.sqrt_sq (hcm x0),← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [mul_sum]
  apply sum_le_sum; intro x _
  simp only [Real.norm_eq_abs,sq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2) (sq_nonneg _)

theorem euc_shift_norm {X : Type*} [Fintype X] (e : X ≃ X) (q : X → ℝ) :
    ‖(WithLp.toLp 2 (fun x => q (e x)) : EuclideanSpace ℝ X)‖=‖(WithLp.toLp 2 q : EuclideanSpace ℝ X)‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun x => ‖q x‖^2)

theorem euc_add_le {X : Type*} [Fintype X] (u w : X → ℝ) :
    ‖(WithLp.toLp 2 (fun x => u x+w x) : EuclideanSpace ℝ X)‖ ≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ X)‖+‖(WithLp.toLp 2 w : EuclideanSpace ℝ X)‖ := by
  have : (WithLp.toLp 2 (fun x => u x+w x) : EuclideanSpace ℝ X)=WithLp.toLp 2 u+WithLp.toLp 2 w := rfl
  rw [this]; exact norm_add_le _ _

theorem euc_sub_le {X : Type*} [Fintype X] (u w : X → ℝ) :
    ‖(WithLp.toLp 2 (fun x => u x-w x) : EuclideanSpace ℝ X)‖ ≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ X)‖+‖(WithLp.toLp 2 w : EuclideanSpace ℝ X)‖ := by
  have : (WithLp.toLp 2 (fun x => u x-w x) : EuclideanSpace ℝ X)=WithLp.toLp 2 u-WithLp.toLp 2 w := rfl
  rw [this]; exact norm_sub_le _ _

theorem euc_neg (u : Face M → ℝ) :
    ‖(WithLp.toLp 2 (fun x => -u x) : EuclideanSpace ℝ (Face M))‖=‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Face M))‖ := by
  have : (WithLp.toLp 2 (fun x => -u x) : EuclideanSpace ℝ (Face M))=-WithLp.toLp 2 u := rfl
  rw [this,norm_neg]

/-- The four transverse neighbours of a layer have the layer's norm. -/
theorem layer_shift_norm (q : Field n M) (a : Fin (n+1)) (d : Face M) :
    ‖(WithLp.toLp 2 (fun x : Face M => q (a,x+d)) : EuclideanSpace ℝ (Face M))‖=‖layerV q a‖ :=
  euc_shift_norm (Equiv.addRight d) (fun x => q (a,x))

/-- **One step inward from the face `0`.** With `|ν²+3εv|≤c_m`, the layer `a+1` of `p` is
bounded by the layers `a`, `a-1` of `p` and the layer `a` of `Kp`, `K` the Hartree matrix. -/
theorem layer_up (ν ε : ℝ) (v p : Field n M) {cm : ℝ} (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm) (a : Fin n) :
    ‖layerV p a.succ‖ ≤ (cm+10)*‖layerV p a.castSucc‖+‖layerV p ⟨a.val-1,by omega⟩‖+
      ‖layerV (hartreeMatrix ν 1 ε v *ᵥ p) a.castSucc‖ := by
  set b := a.castSucc
  set S : Face M → ℝ := fun x => ∑ j : Fin n,if j.succ=b then p (b,x)-p (j.castSucc,x) else 0
  have hpt : ∀ x : Face M,p (a.succ,x)=-(hartreeMatrix ν 1 ε v *ᵥ p) (b,x)+(ν^2+3*ε*v (b,x)+1)*p (b,x)+
      ((p (b,x)-p (b,x+(-1,0)))-(p (b,x+(1,0))-p (b,x)))+
      ((p (b,x)-p (b,x+(0,-1)))-(p (b,x+(0,1))-p (b,x)))+S x := by
    intro x
    rw [hartree_apply]
    have e1 : (∑ j : Fin n,((if j.succ=b then (1:ℝ) else 0)-(if j.castSucc=b then 1 else 0))*
        (p (j.succ,x)-p (j.castSucc,x)))=S x-(p (a.succ,x)-p (b,x)) := by
      simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,S]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        by_cases h : j.succ=b
        · simp only [h,if_true]
        · simp only [h,if_false]
      · have : ∀ j : Fin n,(j.castSucc=b ↔ j=a) := fun j => Fin.castSucc_inj
        simp_rw [this]; rw [Finset.sum_ite_eq']; simp [b]
    rw [e1]
    obtain ⟨x1,x2⟩ := x
    simp only [Prod.mk_add_mk,add_zero,sub_eq_add_neg]
    ring
  have heq : layerV p a.succ=WithLp.toLp 2 (fun x : Face M =>
      ((-(hartreeMatrix ν 1 ε v *ᵥ p) (b,x)+(ν^2+3*ε*v (b,x)+1)*p (b,x))+
      (((p (b,x)-p (b,x+(-1,0)))-(p (b,x+(1,0))-p (b,x)))+
      ((p (b,x)-p (b,x+(0,-1)))-(p (b,x+(0,1))-p (b,x)))))+S x) := by
    unfold layerV; congr 1; funext x; rw [hpt x]; ring
  have hS : ‖(WithLp.toLp 2 S : EuclideanSpace ℝ (Face M))‖ ≤
      ‖layerV p b‖+‖layerV p ⟨a.val-1,by omega⟩‖ := by
    by_cases h0 : a.val=0
    · have : S=fun _ => 0 := by
        funext x; refine sum_eq_zero fun j _ => ?_
        have : j.succ ≠ b := by
          intro h; have := congrArg Fin.val h; simp [b,h0] at this
        simp [this]
      rw [this]
      have : (WithLp.toLp 2 (fun _ : Face M => (0:ℝ)) : EuclideanSpace ℝ (Face M))=0 := rfl
      rw [this,norm_zero]; positivity
    · have hj : ∀ j : Fin n,(j.succ=b ↔ j=⟨a.val-1,by omega⟩) := by
        intro j; simp only [b,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]; omega
      have : S=fun x => p (b,x)-p (⟨a.val-1,by omega⟩,x) := by
        funext x; simp only [S]; simp_rw [hj]; rw [Finset.sum_ite_eq']
        simp only [mem_univ,if_true]; rfl
      rw [this]; exact euc_sub_le _ _
  have hc1 : ∀ x : Face M,|ν^2+3*ε*v (b,x)+1| ≤ cm+1 := fun x =>
    (abs_add_le _ _).trans (by simp only [abs_one]; linarith [hc (b,x)])
  have hm := euc_mul_le (fun x : Face M => ν^2+3*ε*v (b,x)+1) (fun x => p (b,x)) hc1
  have hK := euc_neg (fun x : Face M => (hartreeMatrix ν 1 ε v *ᵥ p) (b,x))
  have s1 := layer_shift_norm p b (-1,0)
  have s2 := layer_shift_norm p b (1,0)
  have s3 := layer_shift_norm p b (0,-1)
  have s4 := layer_shift_norm p b (0,1)
  rw [heq]
  refine (euc_add_le _ _).trans ?_
  refine (add_le_add ((euc_add_le _ _).trans (add_le_add ((euc_add_le _ _).trans (add_le_add hK.le hm))
    ((euc_add_le _ _).trans (add_le_add ((euc_sub_le _ _).trans (add_le_add (euc_sub_le _ _) (euc_sub_le _ _)))
      ((euc_sub_le _ _).trans (add_le_add (euc_sub_le _ _) (euc_sub_le _ _))))))) hS).trans ?_
  simp only [layerV] at s1 s2 s3 s4 ⊢
  rw [s1,s2,s3,s4]
  linarith

/-- **One step inward from the face `n`.** -/
theorem layer_down (ν ε : ℝ) (v p : Field n M) {cm : ℝ} (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm) (a : Fin n) :
    ‖layerV p a.castSucc‖ ≤ (cm+10)*‖layerV p a.succ‖+‖layerV p ⟨min (a.val+2) n,by omega⟩‖+
      ‖layerV (hartreeMatrix ν 1 ε v *ᵥ p) a.succ‖ := by
  set b := a.succ
  set S : Face M → ℝ := fun x => ∑ j : Fin n,if j.castSucc=b then p (j.succ,x)-p (b,x) else 0
  have hpt : ∀ x : Face M,p (a.castSucc,x)=-(hartreeMatrix ν 1 ε v *ᵥ p) (b,x)+(ν^2+3*ε*v (b,x)+1)*p (b,x)+
      ((p (b,x)-p (b,x+(-1,0)))-(p (b,x+(1,0))-p (b,x)))+
      ((p (b,x)-p (b,x+(0,-1)))-(p (b,x+(0,1))-p (b,x)))-S x := by
    intro x
    rw [hartree_apply]
    have e1 : (∑ j : Fin n,((if j.succ=b then (1:ℝ) else 0)-(if j.castSucc=b then 1 else 0))*
        (p (j.succ,x)-p (j.castSucc,x)))=(p (b,x)-p (a.castSucc,x))-S x := by
      simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,S]
      congr 1
      · have : ∀ j : Fin n,(j.succ=b ↔ j=a) := fun j => Fin.succ_inj
        simp_rw [this]; rw [Finset.sum_ite_eq']; simp [b]
      · refine sum_congr rfl fun j _ => ?_
        by_cases h : j.castSucc=b
        · simp only [h,if_true]
        · simp only [h,if_false]
    rw [e1]
    obtain ⟨x1,x2⟩ := x
    simp only [Prod.mk_add_mk,add_zero,sub_eq_add_neg]
    ring
  have heq : layerV p a.castSucc=WithLp.toLp 2 (fun x : Face M =>
      ((-(hartreeMatrix ν 1 ε v *ᵥ p) (b,x)+(ν^2+3*ε*v (b,x)+1)*p (b,x))+
      (((p (b,x)-p (b,x+(-1,0)))-(p (b,x+(1,0))-p (b,x)))+
      ((p (b,x)-p (b,x+(0,-1)))-(p (b,x+(0,1))-p (b,x)))))-S x) := by
    unfold layerV; congr 1; funext x; rw [hpt x]; ring
  have hS : ‖(WithLp.toLp 2 S : EuclideanSpace ℝ (Face M))‖ ≤
      ‖layerV p ⟨min (a.val+2) n,by omega⟩‖+‖layerV p b‖ := by
    by_cases h0 : a.val+1=n
    · have : S=fun _ => 0 := by
        funext x; refine sum_eq_zero fun j _ => ?_
        have : j.castSucc ≠ b := by
          intro h; have := congrArg Fin.val h; simp [b] at this; omega
        simp [this]
      rw [this]
      have : (WithLp.toLp 2 (fun _ : Face M => (0:ℝ)) : EuclideanSpace ℝ (Face M))=0 := rfl
      rw [this,norm_zero]; positivity
    · have hj : ∀ j : Fin n,(j.castSucc=b ↔ j=⟨a.val+1,by omega⟩) := by
        intro j; simp only [b,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      have : S=fun x => p (⟨min (a.val+2) n,by omega⟩,x)-p (b,x) := by
        funext x; simp only [S]; simp_rw [hj]; rw [Finset.sum_ite_eq']
        simp only [mem_univ,if_true]
        have : (⟨a.val+1,by omega⟩ : Fin n).succ=⟨min (a.val+2) n,by omega⟩ := by
          ext; simp only [Fin.val_succ]; omega
        rw [this]
      rw [this]; exact euc_sub_le _ _
  have hc1 : ∀ x : Face M,|ν^2+3*ε*v (b,x)+1| ≤ cm+1 := fun x =>
    (abs_add_le _ _).trans (by simp only [abs_one]; linarith [hc (b,x)])
  have hm := euc_mul_le (fun x : Face M => ν^2+3*ε*v (b,x)+1) (fun x => p (b,x)) hc1
  have hK := euc_neg (fun x : Face M => (hartreeMatrix ν 1 ε v *ᵥ p) (b,x))
  have s1 := layer_shift_norm p b (-1,0)
  have s2 := layer_shift_norm p b (1,0)
  have s3 := layer_shift_norm p b (0,-1)
  have s4 := layer_shift_norm p b (0,1)
  rw [heq]
  refine (euc_sub_le _ _).trans ?_
  refine (add_le_add ((euc_add_le _ _).trans (add_le_add ((euc_add_le _ _).trans (add_le_add hK.le hm))
    ((euc_add_le _ _).trans (add_le_add ((euc_sub_le _ _).trans (add_le_add (euc_sub_le _ _) (euc_sub_le _ _)))
      ((euc_sub_le _ _).trans (add_le_add (euc_sub_le _ _) (euc_sub_le _ _))))))) hS).trans ?_
  simp only [layerV] at s1 s2 s3 s4 ⊢
  rw [s1,s2,s3,s4]
  linarith

/-- **Solving inward layer by layer.** If `f_l(k+1)≤τf_l(k)+f_l(k-1)+f_{l+2}(k)+2f_{l+1}(k)` for
`k<N`, then `f_l(k)≤(τ+4)^k∑_{l'≤l+2k}f_{l'}(0)` for `k≤N`. -/
theorem inward_bound {N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (f : ℕ → ℕ → ℝ) (hf : ∀ l k,0 ≤ f l k)
    (hrec : ∀ l k,k+1 ≤ N → f l (k+1) ≤ τ*f l k+f l (k-1)+f (l+2) k+2*f (l+1) k) :
    ∀ k ≤ N,∀ l,f l k ≤ (τ+4)^k*∑ l' ∈ range (l+2*k+1),f l' 0 := by
  have mono : ∀ a b,a ≤ b → ∑ l' ∈ range a,f l' 0 ≤ ∑ l' ∈ range b,f l' 0 := fun a b h =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hf i 0)
  have S0 : ∀ a,0 ≤ ∑ l' ∈ range a,f l' 0 := fun a => sum_nonneg fun i _ => hf i 0
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk l
    rcases k with _ | k
    · simp only [pow_zero,one_mul,mul_zero,add_zero]
      exact single_le_sum (f:=fun l' => f l' 0) (fun i _ => hf i 0) (mem_range.mpr (by omega))
    · have h1 := ih k (by omega) (by omega)
      have h2 := ih (k-1) (by omega) (by omega)
      have hp : (τ+4)^(k-1) ≤ (τ+4)^k := pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1)
      set T := ∑ l' ∈ range (l+2*(k+1)+1),f l' 0
      have a1 : f l k ≤ (τ+4)^k*T := (h1 l).trans (mul_le_mul_of_nonneg_left (mono _ _ (by omega)) (by positivity))
      have a2 : f l (k-1) ≤ (τ+4)^k*T := (h2 l).trans (mul_le_mul hp (mono _ _ (by omega)) (S0 _) (by positivity))
      have a3 : f (l+2) k ≤ (τ+4)^k*T := (h1 (l+2)).trans (mul_le_mul_of_nonneg_left (mono _ _ (by omega)) (by positivity))
      have a4 : f (l+1) k ≤ (τ+4)^k*T := (h1 (l+1)).trans (mul_le_mul_of_nonneg_left (mono _ _ (by omega)) (by positivity))
      have := hrec l k hk
      have e : (τ+4)^(k+1)*T=τ*((τ+4)^k*T)+(τ+4)^k*T+(τ+4)^k*T+2*((τ+4)^k*T) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left a1 hτ
      linarith

local notation "J" => SlabCoord I

/-- The one-leg generator `B_1=C^T` in energy coordinates `(m,p)`: `B_1(m,p)=(-Up,Um-Γp)`. -/
theorem driftTU_apply (U : Matrix I I ℝ) (hU : Uᵀ=U) (y : J → ℝ) :
    (fun i => ((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inl i))=-(U *ᵥ fun i => y (Sum.inr i)) ∧
    (fun i => ((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inr i))=
      (U *ᵥ fun i => y (Sum.inl i))-fun i => friction i*y (Sum.inr i) := by
  rw [energyDriftMatrix,fromBlocks_transpose,hU]
  have hy : y=Sum.elim (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) := by
    funext k; cases k <;> rfl
  rw [hy,fromBlocks_mulVec]
  simp only [Sum.elim_inl,Sum.elim_inr,transpose_zero,zero_mulVec,zero_add,transpose_neg,neg_mulVec,
    diagonal_transpose,mulVec_diagonal]
  rw [hU]
  constructor
  · rfl
  · funext i; simp [sub_eq_add_neg,mulVec_diagonal]

/-- The momentum part `p_l` of `B_1^ly`. -/
def momL (U : Matrix I I ℝ) (y : J → ℝ) (l : ℕ) : Field n M :=
  fun i => ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y) (Sum.inr i)

theorem momL_succ (U : Matrix I I ℝ) (hU : Uᵀ=U) (y : J → ℝ) (l : ℕ) :
    momL U y (l+1)=(U *ᵥ fun i => ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y) (Sum.inl i))-
      fun i => friction i*momL U y l i := by
  unfold momL
  rw [pow_succ',← mulVec_mulVec]
  exact (driftTU_apply U hU _).2

/-- `p_{l+2}=-Kp_l-Γp_{l+1}` with `K=U²`. -/
theorem momL_two (U : Matrix I I ℝ) (hU : Uᵀ=U) (y : J → ℝ) (l : ℕ) :
    momL U y (l+2)=-((U*U) *ᵥ momL U y l)-fun i => friction i*momL U y (l+1) i := by
  rw [momL_succ U hU y (l+1),pow_succ',← mulVec_mulVec,(driftTU_apply U hU _).1]
  rw [← mulVec_mulVec,mulVec_neg]
  rfl

omit [NeZero M] in
theorem friction_abs_le (i : I) : |friction i| ≤ 2 := by
  unfold friction; split_ifs <;> norm_num

/-- The layer of `Kp_l` is paid by `p_{l+2}` and the face momentum `Γp_{l+1}`. -/
theorem layer_K_mom (U : Matrix I I ℝ) (hU : Uᵀ=U) (y : J → ℝ) (l : ℕ) (b : Fin (n+1)) :
    ‖layerV ((U*U) *ᵥ momL U y l) b‖ ≤ ‖layerV (momL U y (l+2)) b‖+2*‖layerV (momL U y (l+1)) b‖ := by
  have e : (U*U) *ᵥ momL U y l=-momL U y (l+2)-fun i => friction i*momL U y (l+1) i := by
    rw [momL_two U hU]; abel
  rw [e]
  have : layerV (-momL U y (l+2)-fun i => friction i*momL U y (l+1) i) b=
      WithLp.toLp 2 (fun x => (fun x => -momL U y (l+2) (b,x)) x-(fun x => friction (b,x)*momL U y (l+1) (b,x)) x) := rfl
  rw [this]
  refine (euc_sub_le _ _).trans (add_le_add (euc_neg _).le ?_)
  exact euc_mul_le (fun x : Face M => friction (b,x)) (fun x => momL U y (l+1) (b,x)) (fun x => friction_abs_le _)

/-- **Face `0`: the layers to depth `k` are paid by the face values of `p_{l'}`, `l'≤l+2k`.** -/
theorem face_inward_zero (ν ε : ℝ) (U : Matrix I I ℝ) (hU : Uᵀ=U) (v : Field n M)
    (hK : U*U=hartreeMatrix ν 1 ε v) {cm : ℝ} (hcm : 0 ≤ cm) (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm) (y : J → ℝ) :
    ∀ k (hk : k ≤ n) l,‖layerV (momL U y l) ⟨k,by omega⟩‖ ≤
      (cm+14)^k*∑ l' ∈ range (l+2*k+1),‖layerV (momL U y l') 0‖ := by
  set f : ℕ → ℕ → ℝ := fun l k => if h : k ≤ n then ‖layerV (momL U y l) ⟨k,by omega⟩‖ else 0
  have hf : ∀ l k,0 ≤ f l k := fun l k => by simp only [f]; split_ifs <;> positivity
  have hrec : ∀ l k,k+1 ≤ n → f l (k+1) ≤ (cm+10)*f l k+f l (k-1)+f (l+2) k+2*f (l+1) k := by
    intro l k hk
    have := layer_up ν ε v (momL U y l) hc ⟨k,hk⟩
    rw [← hK] at this
    have h2 := layer_K_mom U hU y l (⟨k,hk⟩ : Fin n).castSucc
    simp only [f,dif_pos hk,dif_pos (by omega : k ≤ n),dif_pos (by omega : k-1 ≤ n)]
    have e1 : (⟨k,hk⟩ : Fin n).succ=⟨k+1,by omega⟩ := rfl
    have e2 : (⟨k,hk⟩ : Fin n).castSucc=⟨k,by omega⟩ := rfl
    rw [e1,e2] at this; rw [e2] at h2
    linarith
  intro k hk l
  have := inward_bound (by linarith : 0 ≤ cm+10) f hf hrec k hk l
  simp only [f,dif_pos hk,dif_pos (Nat.zero_le n)] at this
  rw [show cm+14=cm+10+4 by ring]
  exact this

/-- **Face `n`: the same inward bound from the other face.** -/
theorem face_inward_last (ν ε : ℝ) (U : Matrix I I ℝ) (hU : Uᵀ=U) (v : Field n M)
    (hK : U*U=hartreeMatrix ν 1 ε v) {cm : ℝ} (hcm : 0 ≤ cm) (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm) (y : J → ℝ) :
    ∀ k (hk : k ≤ n) l,‖layerV (momL U y l) ⟨n-k,by omega⟩‖ ≤
      (cm+14)^k*∑ l' ∈ range (l+2*k+1),‖layerV (momL U y l') (Fin.last n)‖ := by
  set f : ℕ → ℕ → ℝ := fun l k => if h : k ≤ n then ‖layerV (momL U y l) ⟨n-k,by omega⟩‖ else 0
  have hf : ∀ l k,0 ≤ f l k := fun l k => by simp only [f]; split_ifs <;> positivity
  have hrec : ∀ l k,k+1 ≤ n → f l (k+1) ≤ (cm+10)*f l k+f l (k-1)+f (l+2) k+2*f (l+1) k := by
    intro l k hk
    have := layer_down ν ε v (momL U y l) hc ⟨n-k-1,by omega⟩
    rw [← hK] at this
    have h2 := layer_K_mom U hU y l (⟨n-k-1,by omega⟩ : Fin n).succ
    simp only [f,dif_pos hk,dif_pos (by omega : k ≤ n),dif_pos (by omega : k-1 ≤ n)]
    have e1 : (⟨n-k-1,by omega⟩ : Fin n).castSucc=⟨n-(k+1),by omega⟩ := by ext; simp; omega
    have e2 : (⟨n-k-1,by omega⟩ : Fin n).succ=⟨n-k,by omega⟩ := by ext; simp; omega
    have e3 : (⟨min (n-k-1+2) n,by omega⟩ : Fin (n+1))=⟨n-(k-1),by omega⟩ := by ext; simp; omega
    simp only [e1,e2] at this h2
    rw [e3] at this
    linarith
  intro k hk l
  have := inward_bound (by linarith : 0 ≤ cm+10) f hf hrec k hk l
  simp only [f,dif_pos hk,dif_pos (Nat.zero_le n),Nat.sub_zero] at this
  rw [show cm+14=cm+10+4 by ring]
  exact this

/-- The face momentum `‖P_l(y)‖=‖ΓB_1^ly‖`. -/
def faceMom (U : Matrix I I ℝ) (y : J → ℝ) (l : ℕ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => friction i*momL U y l i) : EuclideanSpace ℝ I)‖

theorem layer_face_le (q : Field n M) (b : Fin (n+1)) (hb : b=0 ∨ b=Fin.last n) :
    ‖layerV q b‖ ≤ ‖(WithLp.toLp 2 (fun i => friction i*q i) : EuclideanSpace ℝ I)‖ := by
  rw [layerV,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type (f:=fun i : I => ‖friction i*q i‖^2)]
  have hf : ∀ x : Face M,1 ≤ friction ((b,x) : I) := by
    intro x; unfold friction
    rcases hb with h | h <;> subst h <;> split_ifs <;> simp_all
  calc ∑ x : Face M,‖q (b,x)‖^2 ≤ ∑ x : Face M,‖friction (b,x)*q (b,x)‖^2 := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul,mul_pow]
        have : 1 ≤ ‖friction ((b,x) : I)‖^2 := by
          rw [Real.norm_eq_abs,sq_abs]; nlinarith [hf x]
        nlinarith [sq_nonneg ‖q (b,x)‖]
    _ ≤ _ := single_le_sum (f:=fun a : Fin (n+1) => ∑ x : Face M,‖friction (a,x)*q (a,x)‖^2)
          (fun a _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ b)

/-- **le:dir-boundary, first inequality** (energy coordinates). For a fixed depth `d`, on every layer
within distance `d` of a face, the layer of `(Um,p)` is bounded by the face momenta `P_l(y)`,
`l≤2d+1`, with a constant depending only on `c_m` and `d`. Here `Um=-K_Hz`-type local coordinate:
`U m=p_1+Γp_0` (see `momL_succ`). -/
theorem dir_band_layer (ν ε : ℝ) (U : Matrix I I ℝ) (hU : Uᵀ=U) (v : Field n M)
    (hK : U*U=hartreeMatrix ν 1 ε v) {cm : ℝ} (hcm : 0 ≤ cm) (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm)
    (y : J → ℝ) (d : ℕ) (a : Fin (n+1)) (ha : endDepth a ≤ d) :
    ‖layerV (U *ᵥ fun i => y (Sum.inl i)) a‖+‖layerV (fun i => y (Sum.inr i)) a‖ ≤
      4*(cm+14)^d*∑ l ∈ range (2*d+2),faceMom U y l := by
  have hp0 : (fun i => y (Sum.inr i))=momL U y 0 := by funext i; simp [momL]
  have hUm : (U *ᵥ fun i => y (Sum.inl i))=momL U y 1+fun i => friction i*momL U y 0 i := by
    have := momL_succ U hU y 0
    simp only [pow_zero,one_mulVec] at this
    rw [this]; abel
  have hc1 : 1 ≤ cm+14 := by linarith
  -- a layer of `p_l`, `l≤1`, within depth `d`
  have key : ∀ l ≤ 1,‖layerV (momL U y l) a‖ ≤ (cm+14)^d*∑ l' ∈ range (2*d+2),faceMom U y l' := by
    intro l hl
    have hF0 : ∀ N,0 ≤ ∑ l' ∈ range N,faceMom U y l' := fun N => sum_nonneg fun _ _ => norm_nonneg _
    rcases le_total a.val (n-a.val) with h | h
    · have hk : a.val ≤ d := by unfold endDepth at ha; omega
      have := face_inward_zero ν ε U hU v hK hcm hc y a.val (by omega) l
      refine this.trans (mul_le_mul (pow_le_pow_right₀ hc1 hk) ?_ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      exact (sum_le_sum fun l' _ => layer_face_le _ 0 (Or.inl rfl)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => norm_nonneg _))
    · have hk : n-a.val ≤ d := by unfold endDepth at ha; omega
      have := face_inward_last ν ε U hU v hK hcm hc y (n-a.val) (by omega) l
      have ea : (⟨n-(n-a.val),by omega⟩ : Fin (n+1))=a := by ext; simp; omega
      rw [ea] at this
      refine this.trans (mul_le_mul (pow_le_pow_right₀ hc1 hk) ?_ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      exact (sum_le_sum fun l' _ => layer_face_le _ (Fin.last n) (Or.inr rfl)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => norm_nonneg _))
  have k0 := key 0 (by omega)
  have k1 := key 1 le_rfl
  have hg : ‖layerV (fun i => friction i*momL U y 0 i) a‖ ≤ 2*‖layerV (momL U y 0) a‖ :=
    euc_mul_le (fun x : Face M => friction (a,x)) (fun x => momL U y 0 (a,x)) (fun x => friction_abs_le _)
  have hadd : ‖layerV (momL U y 1+fun i => friction i*momL U y 0 i) a‖ ≤
      ‖layerV (momL U y 1) a‖+‖layerV (fun i => friction i*momL U y 0 i) a‖ := euc_add_le _ _
  rw [hUm,hp0]
  linarith

omit [NeZero M] in
theorem band_card (d : ℕ) :
    ((univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d)).card ≤ 2*(d+1) := by
  have hsub : (univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d) ⊆
      (range (d+1)).image (fun k => (⟨min k n,by omega⟩ : Fin (n+1))) ∪
        (range (d+1)).image (fun k => (⟨n-k,by omega⟩ : Fin (n+1))) := by
    intro a ha
    simp only [mem_filter,mem_univ,true_and,endDepth] at ha
    simp only [mem_union,mem_image,mem_range]
    rcases le_total a.val (n-a.val) with h | h
    · left; exact ⟨a.val,by omega,by ext; simp; omega⟩
    · right; exact ⟨n-a.val,by omega,by ext; simp; omega⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_image_le (s:=range (d+1)) (f:=fun k => (⟨min k n,by omega⟩ : Fin (n+1)))
  have := card_image_le (s:=range (d+1)) (f:=fun k => (⟨n-k,by omega⟩ : Fin (n+1)))
  simp only [card_range] at *
  omega

/-- **le:dir-boundary, first inequality, summed over the face band.** -/
theorem dir_band (ν ε : ℝ) (U : Matrix I I ℝ) (hU : Uᵀ=U) (v : Field n M)
    (hK : U*U=hartreeMatrix ν 1 ε v) {cm : ℝ} (hcm : 0 ≤ cm) (hc : ∀ i,|ν^2+3*ε*v i| ≤ cm)
    (y : J → ℝ) (d : ℕ) :
    ∑ a ∈ (univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d),
        (‖layerV (U *ᵥ fun i => y (Sum.inl i)) a‖^2+‖layerV (fun i => y (Sum.inr i)) a‖^2) ≤
      (2*(d+1))*(16*(cm+14)^(2*d)*(2*d+2))*∑ l ∈ range (2*d+2),faceMom U y l^2 := by
  set S := ∑ l ∈ range (2*d+2),faceMom U y l
  have hCS : S^2 ≤ (2*d+2)*∑ l ∈ range (2*d+2),faceMom U y l^2 := by
    have := sq_sum_le_card_mul_sum_sq (s:=range (2*d+2)) (f:=fun l => faceMom U y l)
    simp only [card_range] at this; push_cast at this; exact this
  have each : ∀ a ∈ (univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d),
      ‖layerV (U *ᵥ fun i => y (Sum.inl i)) a‖^2+‖layerV (fun i => y (Sum.inr i)) a‖^2 ≤
        16*(cm+14)^(2*d)*(2*d+2)*∑ l ∈ range (2*d+2),faceMom U y l^2 := by
    intro a ha
    simp only [mem_filter,mem_univ,true_and] at ha
    have h := dir_band_layer ν ε U hU v hK hcm hc y d a ha
    have hA := norm_nonneg (layerV (U *ᵥ fun i => y (Sum.inl i)) a)
    have hB := norm_nonneg (layerV (fun i => y (Sum.inr i)) a)
    have h2 : (‖layerV (U *ᵥ fun i => y (Sum.inl i)) a‖+‖layerV (fun i => y (Sum.inr i)) a‖)^2 ≤
        (4*(cm+14)^d*S)^2 := pow_le_pow_left₀ (by positivity) h 2
    have e : (4*(cm+14)^d*S)^2=16*(cm+14)^(2*d)*S^2 := by ring
    have hp : 0 ≤ 16*(cm+14)^(2*d) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hCS hp]
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := band_card (n:=n) d
  have h0 : 0 ≤ 16*(cm+14)^(2*d)*(2*d+2)*∑ l ∈ range (2*d+2),faceMom U y l^2 := by
    have : 0 ≤ ∑ l ∈ range (2*d+2),faceMom U y l^2 := sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have : (((univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d)).card:ℝ) ≤ 2*(d+1) := by
    exact_mod_cast hc
  nlinarith

/-- **le:dir-boundary, first inequality, on the physical slab.** With `B_1=C^T` the one-leg
generator of the self-consistent open slab, `y=(m,p)` in energy coordinates, and `d` a fixed
depth: `∑_{layers within d of a face}(‖(Um)_a‖²+‖p_a‖²)≤C_d∑_{l≤2d+1}‖ΓB_1^ly‖²`, with
`C_d` depending only on `ν` and `d`. -/
theorem dir_band_slab {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (y : J → ℝ) (d : ℕ) :
    ∑ a ∈ (univ : Finset (Fin (n+1))).filter (fun a => endDepth a ≤ d),
        (‖layerV (hartreeEnergyRoot n M hν zero_le_one hε hs *ᵥ fun i => y (Sum.inl i)) a‖^2+
          ‖layerV (fun i => y (Sum.inr i)) a‖^2) ≤
      (2*(d+1))*(16*(2*ν^2+14)^(2*d)*(2*d+2))*
        ∑ l ∈ range (2*d+2),faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2 := by
  have hc : ∀ i,|ν^2+3*ε*hartreeProfile n M hν zero_le_one hε hs i| ≤ 2*ν^2 := by
    intro i
    obtain ⟨h0,h1⟩ := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1 i
    have hν2 : 0<ν^2 := by positivity
    have : 3*ε*hartreeProfile n M hν zero_le_one hε hs i ≤ 3*ε*(1/ν^2) := by gcongr
    have : 3*ε*(1/ν^2) ≤ ν^2 := by
      rw [mul_one_div,div_le_iff₀ hν2]; nlinarith
    rw [abs_of_nonneg (by positivity)]; linarith
  exact dir_band ν ε _ (root_symm hν zero_le_one hε hs) _ (physical_energy_root_square hν zero_le_one hε hs)
    (by positivity) hc y d
