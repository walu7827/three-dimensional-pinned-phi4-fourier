import SlabHeat3D.M4GrShiftFace
import SlabHeat3D.M4GrLayerThird
import SlabHeat3D.M4GrLayerStar

/-!
# M4, le:gr-shift, first bound: `‖(C_j-J_j)Z‖` paid by the face layers

growing.tex, le:gr-shift: "Replace the open-slab self-consistent stiffness by
the bare one, keeping the friction; the generators differ by `O(ε)` ... Between
the bare open slab and the periodic lattice only the cut bonds, the free-end
diagonal and the friction differ, all at the faces. The difference of the
positive and negative square roots of the stiffness has a kernel decaying
exponentially in the sum of the depths and transversely ... These differences
acting on `Z` are paid by Lemma gr-layer, which gives the first bound."

`J` is the bare periodic one-leg generator `((0,√K_per),(-√K_per,0))ᵀ`, `C` the
open-slab one. Split `Cᵀ=Jᵀ+D(U-U₀)+D(U₀-√K_per)-Γ`:
* `D(U-U₀)` costs `3ε/(2ν³)` per leg (`root_shift_op`);
* `Γ` costs `√j(‖Z‖‖C_jZ‖)^{1/2}` (le:gr-layer, first bound);
* `D(U₀-√K_per)` is cut into input layers: on layer `l` its Schur norm is at most
  `Ae^{-s·depth(l)}` (`face_root_decay`), so it costs `A'·sup_l‖E_{i,l}Z‖`.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix Tensor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Schur test** with row sums `R` and column sums `C`. -/
theorem schur_rc (A : Matrix X X ℝ) {R C : ℝ} (hR : 0 ≤ R) (hrow : ∀ c,∑ s,|A c s| ≤ R)
    (hcol : ∀ s,∑ c,|A c s| ≤ C) (v : X → ℝ) :
    ∑ c,(∑ s,A c s*v s)^2 ≤ R*C*∑ c,v c^2 := by
  have row : ∀ c,(∑ s,A c s*v s)^2 ≤ R*∑ s,(abs (A c s))*v s^2 := by
    intro c
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s => Real.sqrt |A c s|)
      (fun s => Real.sqrt (abs (A c s))*|v s|)
    have e1 : ∀ s,Real.sqrt (abs (A c s))*(Real.sqrt (abs (A c s))*|v s|)=(abs (A c s))*|v s| := fun s => by
      rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∀ s,(Real.sqrt (abs (A c s))*|v s|)^2=(abs (A c s))*v s^2 := fun s => by
      rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
    simp only [e1,e2,Real.sq_sqrt (abs_nonneg _)] at cs
    have ab : |∑ s,A c s*v s| ≤ ∑ s,(abs (A c s))*|v s| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s _ => abs_mul _ _))
    have h1 : (∑ s,A c s*v s)^2 ≤ (∑ s,(abs (A c s))*|v s|)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ab 2
    have h2 : 0 ≤ ∑ s,(abs (A c s))*v s^2 := sum_nonneg fun s _ => by positivity
    calc _ ≤ _ := h1
      _ ≤ _ := cs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow c) h2
  calc ∑ c,(∑ s,A c s*v s)^2 ≤ ∑ c,R*∑ s,(abs (A c s))*v s^2 := sum_le_sum fun c _ => row c
    _ = R*∑ s,v s^2*∑ c,|A c s| := by
        rw [← mul_sum,sum_comm]; congr 1; exact sum_congr rfl fun s _ => by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
    _ ≤ R*∑ s,v s^2*C := mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hcol s) (sq_nonneg _)) hR
    _ = R*C*∑ c,v c^2 := by rw [← sum_mul]; ring

end generic

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The site of a coordinate. -/
def jSite (z : J) : I := Sum.elim id id z

/-- The projection `E_l` on normal layer `l`, on one leg. -/
def layerP (l : Fin (n+1)) : Matrix J J ℝ := diagonal fun z => if (jSite z).1=l then 1 else 0

theorem layerSet_mem (l : Fin (n+1)) (z : J) : z ∈ layerSet (M:=M) l ↔ (jSite z).1=l := by
  simp [layerSet,jSite]

theorem layerP_sum : ∑ l,layerP (n:=n) (M:=M) l=1 := by
  ext a b
  simp only [layerP,Matrix.sum_apply,diagonal_apply,one_apply]
  by_cases h : a=b
  · simp [h]
  · simp [h]

theorem layerP_idem (l : Fin (n+1)) : layerP (n:=n) (M:=M) l*layerP l=layerP l := by
  rw [layerP,diagonal_mul_diagonal]
  congr 1; ext z; split_ifs <;> simp

/-- `‖E_{i,l}Z‖²` is the layer mass of gr-layer. -/
theorem layerP_norm_sq {j : ℕ} (i : Fin j) (l : Fin (n+1)) (Z : Ten J j) :
    ‖legOp (layerP (n:=n) (M:=M) l) i Z‖^2=
      ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ layerSet (M:=M) l),Z.ofLp t^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [legOp_apply,layerP,diagonal_apply,Real.norm_eq_abs,sq_abs,layerSet_mem]
  rw [Finset.sum_eq_single (t i)]
  · simp only [if_true,Function.update_eq_self]; split_ifs <;> simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The face bound in exponential form. -/
theorem face_root_exp {ν : ℝ} (hν : 0<ν) :
    ∃ s>0,∃ L>0,∀ (n M : ℕ) [NeZero M] (x y : Site n M),
      |(freeRoot n M hν-bareRoot ν n M) x y| ≤ L*Real.exp (-s*faceDist x y) := by
  obtain ⟨q,hq,L,lp,h⟩ := face_root_decay hν
  have lq := Real.log_neg hq.1 hq.2
  refine ⟨-Real.log q/2,by linarith,L*Real.exp (-Real.log q/2),by positivity,?_⟩
  intro n M _ x y
  refine (h n M x y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ lp.le
  rw [← Real.exp_add,← Real.rpow_natCast,Real.rpow_def_of_pos hq.1,Real.exp_le_exp]
  have hk : (faceDist x y:ℝ) ≤ 2*((faceDist x y/2 : ℕ):ℝ)+1 := by
    have := Nat.lt_succ_iff.mp (Nat.lt_succ_of_le (Nat.le_refl (faceDist x y)))
    have e : faceDist x y ≤ 2*(faceDist x y/2)+1 := by omega
    exact_mod_cast e
  nlinarith

theorem vm_sum {s : ℝ} (hs : 0<s) (b : ZMod M) :
    ∑ a : ZMod M,Real.exp (-s*((a-b).valMinAbs.natAbs:ℕ)) ≤ 2*(1+1/s) := by
  have := displacement_sum (fun a : ZMod M => (a-b).valMinAbs)
    (fun a a' h => by simpa using ZMod.injective_valMinAbs h) hs
  simpa using this

theorem depth_sum {s : ℝ} (hs : 0<s) :
    ∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ)) ≤ 4*(1+1/s) := by
  have a := displacement_sum (fun h : Fin (n+1) => (h.val:ℤ)) (fun a b h => Fin.ext (by simp only at h; exact_mod_cast h)) hs
  have b := displacement_sum (fun h : Fin (n+1) => (n:ℤ)-h.val) (fun a b h => Fin.ext (by simp only at h; omega)) hs
  have pt : ∀ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ)) ≤
      Real.exp (-s*((h.val:ℤ)).natAbs)+Real.exp (-s*((n:ℤ)-h.val).natAbs) := by
    intro h
    have hh := h.isLt
    rcases le_total h.val (n-h.val) with c|c
    · rw [min_eq_left c]
      have : ((h.val:ℤ)).natAbs=h.val := by simp
      rw [this]; linarith [Real.exp_pos (-s*((n:ℤ)-h.val).natAbs)]
    · rw [min_eq_right c]
      have : ((n:ℤ)-h.val).natAbs=n-h.val := by omega
      rw [this]; linarith [Real.exp_pos (-s*((h.val:ℤ)).natAbs)]
  calc _ ≤ ∑ h : Fin (n+1),(Real.exp (-s*((h.val:ℤ)).natAbs)+Real.exp (-s*((n:ℤ)-h.val).natAbs)) :=
        sum_le_sum fun h _ => pt h
    _ ≤ _ := by rw [sum_add_distrib]; linarith

theorem faceDist_exp (s : ℝ) (x y : I) :
    Real.exp (-s*faceDist x y)=Real.exp (-s*faceDepth x)*Real.exp (-s*faceDepth y)*
      (Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ))) := by
  simp only [← Real.exp_add]
  congr 1
  unfold faceDist trd; push_cast; ring

theorem trans_sum {s : ℝ} (hs : 0<s) (x : I) :
    ∑ w : Face M,Real.exp (-s*((w.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((w.2-x.2.2).valMinAbs.natAbs:ℕ)) ≤
      (2*(1+1/s))^2 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul (vm_sum hs _) (vm_sum hs _) (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

theorem trans_sum' {s : ℝ} (hs : 0<s) (y : I) :
    ∑ w : Face M,Real.exp (-s*((y.2.1-w.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-w.2).valMinAbs.natAbs:ℕ)) ≤
      (2*(1+1/s))^2 := by
  have e : ∀ b a : ZMod M,(b-a).valMinAbs.natAbs=(a-b).valMinAbs.natAbs := fun b a => by
    rw [←neg_sub a b,ZMod.natAbs_valMinAbs_neg]
  simp only [e y.2.1,e y.2.2]
  exact trans_sum hs y

/-- Row sum of `D(X)E_l`: exactly one block per row. -/
theorem rootPert_row (X : Matrix I I ℝ) (l : Fin (n+1)) (a : J) :
    ∑ b,|(rootPert X*layerP l : Matrix J J ℝ) a b| ≤ ∑ y : I,if y.1=l then |X (jSite a) y| else 0 := by
  rcases a with x|x <;>
  · simp only [mul_diagonal,layerP,rootPert,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,zero_mul,abs_zero,sum_const_zero,zero_add,add_zero,
      neg_apply,abs_neg,abs_mul,jSite,Sum.elim_inl,Sum.elim_inr,id]
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    split_ifs <;> simp

theorem rootPert_col (X : Matrix I I ℝ) (l : Fin (n+1)) (b : J) :
    ∑ a,|(rootPert X*layerP l : Matrix J J ℝ) a b| ≤ if (jSite b).1=l then ∑ x : I,|X x (jSite b)| else 0 := by
  rcases b with y|y <;>
  · simp only [mul_diagonal,layerP,rootPert,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,zero_mul,abs_zero,sum_const_zero,zero_add,add_zero,
      neg_apply,abs_neg,abs_mul,jSite,Sum.elim_inl,Sum.elim_inr,id]
    split_ifs <;> simp

/-- **One input layer of the root difference**: Schur constant `≤A e^{-s·depth(l)}`. -/
theorem layer_leg_bound {s L : ℝ} (hs : 0<s) (hL : 0 ≤ L) (X : Matrix I I ℝ)
    (hX : ∀ x y,|X x y| ≤ L*Real.exp (-s*faceDist x y)) (l : Fin (n+1)) {j : ℕ} (i : Fin j) (Z : Ten J j) :
    ‖legOp (rootPert X*layerP l) i Z‖ ≤
      L*(2*(1+1/s))^2*(1+4*(1+1/s))*Real.exp (-s*(min l.val (n-l.val):ℕ))*‖legOp (layerP l) i Z‖ := by
  set T := (2*(1+1/s))^2
  set N := 4*(1+1/s)
  set el := Real.exp (-s*(min l.val (n-l.val):ℕ))
  have hT : 0 ≤ T := by positivity
  have hN : 0 ≤ N := by positivity
  have hel : 0 < el := Real.exp_pos _
  have e1 : legOp (rootPert X*layerP l) i Z=legOp (rootPert X*layerP l) i (legOp (layerP l) i Z) := by
    have h : rootPert X*layerP l=(rootPert X*layerP l)*layerP l := by rw [mul_assoc,layerP_idem]
    conv_lhs => rw [h]
    rw [← legOp_mul]; rfl
  rw [e1]
  have hdl : ∀ y : I,y.1=l → Real.exp (-s*faceDepth y)=el := by
    intro y hy; unfold faceDepth; rw [hy]
  have hrow : ∀ a,∑ b,|(rootPert X*layerP l : Matrix J J ℝ) a b| ≤ L*el*T := by
    intro a
    refine (rootPert_row X l a).trans ?_
    set x := jSite a
    calc ∑ y : I,(if y.1=l then |X x y| else 0)
        ≤ ∑ y : I,if y.1=l then L*el*(Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*
            Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ))) else 0 := by
          refine sum_le_sum fun y _ => ?_
          split_ifs with hy
          · refine (hX x y).trans ?_
            rw [faceDist_exp,hdl y hy]
            have : Real.exp (-s*faceDepth x) ≤ 1 := Real.exp_le_one_iff.mpr (by
              have : (0:ℝ) ≤ faceDepth x := Nat.cast_nonneg _; nlinarith)
            have h0 : 0 ≤ Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*
                Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ)) := by positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hel.le) h0
            nlinarith
          · exact le_rfl
      _ = L*el*∑ w : Face M,Real.exp (-s*((w.1-x.2.1).valMinAbs.natAbs:ℕ))*
            Real.exp (-s*((w.2-x.2.2).valMinAbs.natAbs:ℕ)) := by
          rw [Fintype.sum_prod_type,Finset.sum_eq_single l]
          · simp only [if_true,mul_sum]
          · intro b _ hb; simp [hb]
          · simp
      _ ≤ L*el*T := mul_le_mul_of_nonneg_left (trans_sum hs x) (by positivity)
  have hcol : ∀ b,∑ a,|(rootPert X*layerP l : Matrix J J ℝ) a b| ≤ L*el*(N*T) := by
    intro b
    refine (rootPert_col X l b).trans ?_
    split_ifs with hb
    · set y := jSite b
      calc ∑ x : I,|X x y| ≤ ∑ x : I,L*el*(Real.exp (-s*(min x.1.val (n-x.1.val):ℕ))*
            (Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ)))) := by
            refine sum_le_sum fun x _ => (hX x y).trans (le_of_eq ?_)
            rw [faceDist_exp,hdl y hb]; unfold faceDepth; ring
        _ = L*el*((∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ)))*
            ∑ w : Face M,Real.exp (-s*((y.2.1-w.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-w.2).valMinAbs.natAbs:ℕ))) := by
            rw [← mul_sum,Fintype.sum_prod_type,sum_mul]
            simp only [mul_sum]
        _ ≤ L*el*(N*T) := mul_le_mul_of_nonneg_left (mul_le_mul (depth_sum hs) (trans_sum' hs y)
            (sum_nonneg fun _ _ => by positivity) hN) (by positivity)
    · positivity
  have hc0 : 0 ≤ L*T*(1+N)*el := by positivity
  have key := norm_legOp_le (rootPert X*layerP l) i hc0 (fun v => by
    refine (schur_rc _ (by positivity) hrow hcol v).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    have : N ≤ (1+N)^2 := by nlinarith
    have h2 : 0 ≤ L*el*T := by positivity
    calc L*el*T*(L*el*(N*T)) = (L*el*T)^2*N := by ring
      _ ≤ (L*el*T)^2*(1+N)^2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring) (legOp (layerP l) i Z)
  refine key.trans (le_of_eq ?_)
  ring

/-- **All layers of the root difference**: `‖D(U₀-√K_per)_iZ‖≤A·sup_l‖E_{i,l}Z‖`,
uniformly in `n,M`. -/
theorem face_leg_bound {ν : ℝ} (hν : 0<ν) :
    ∃ A ≥ 0,∀ (n M : ℕ) [NeZero M] {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},
      (∀ l,‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ m) →
      ‖legOp (rootPert (freeRoot n M hν-bareRoot ν n M)) i Z‖ ≤ A*m := by
  obtain ⟨s,hs,L,lp,h⟩ := face_root_exp hν
  set B := L*(2*(1+1/s))^2*(1+4*(1+1/s))
  have hB : 0 ≤ B := by positivity
  refine ⟨B*(4*(1+1/s)),by positivity,?_⟩
  intro n M _ j i Z m hm
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have e : rootPert (freeRoot n M hν-bareRoot ν n M)=∑ l,rootPert (freeRoot n M hν-bareRoot ν n M)*layerP l := by
    rw [← mul_sum,layerP_sum,mul_one]
  rw [e,legOp_sum,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l,‖legOp (rootPert (freeRoot n M hν-bareRoot ν n M)*layerP l) i Z‖
      ≤ ∑ l : Fin (n+1),B*Real.exp (-s*(min l.val (n-l.val):ℕ))*m := sum_le_sum fun l _ => by
        refine (layer_leg_bound hs lp.le _ (h n M) l i Z).trans ?_
        exact mul_le_mul_of_nonneg_left (hm l) (by positivity)
    _ = B*m*∑ l : Fin (n+1),Real.exp (-s*(min l.val (n-l.val):ℕ)) := by
        rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ ≤ B*m*(4*(1+1/s)) := mul_le_mul_of_nonneg_left (depth_sum hs) (by positivity)
    _ = _ := by ring

theorem bare_root_symm {ν : ℝ} (hν : 0<ν) : (bareRoot ν n M)ᵀ=bareRoot ν n M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (bare_root_positive (n:=n) (M:=M) hν).isHermitian.eq

/-- The bare periodic one-leg generator, `J=((0,√K_per),(-√K_per,0))`. -/
def perDrift (ν : ℝ) (n M : ℕ) [NeZero M] : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  freeDrift (bareRoot ν n M)

theorem rootPert_add (X Y : Matrix I I ℝ) : rootPert (X+Y)=rootPert X+rootPert Y := by
  rw [rootPert,rootPert,rootPert,fromBlocks_add]; congr 1 <;> simp; abel

/-- **le:gr-shift, first bound, `C_j-J_j`**: with `U` the self-consistent open
root, `‖(C_j-J_j)Z‖≤j·3ε/(2ν³)‖Z‖+jA·m+√j(‖Z‖‖C_jZ‖)^{1/2}`, where `m` bounds
every face-layer norm `‖E_{i,l}Z‖`. -/
theorem gr_shift_first {ν : ℝ} (hν : 0<ν) :
    ∃ A ≥ 0,∀ (n M : ℕ) [NeZero M],0<n → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {j : ℕ}
      (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ i l,‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ m) →
      ‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z-cSum (perDrift ν n M)ᵀ Z‖ ≤
        j*rootShiftC ν ε*‖Z‖+j*(A*m)+
          Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖) := by
  obtain ⟨A,hA,hf⟩ := face_leg_bound hν
  refine ⟨A,hA,?_⟩
  intro n M _ hn ε hε hs j Z m hm
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hp := bare_root_symm (n:=n) (M:=M) hν
  have split := driftT_split (n:=n) (M:=M) hu hp
  have ecs : cSum (energyDriftMatrix U)ᵀ Z-cSum (perDrift ν n M)ᵀ Z=
      ∑ l,legOp (rootPert (U-freeRoot n M hν)) l Z+∑ l,legOp (rootPert (freeRoot n M hν-bareRoot ν n M)) l Z-
        ∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z := by
    rw [split,perDrift,show U-bareRoot ν n M=(U-freeRoot n M hν)+(freeRoot n M hν-bareRoot ν n M) by abel,
      rootPert_add]
    simp only [cSum,ContinuousLinearMap.sum_apply,sub_eq_add_neg,legOp_add,ContinuousLinearMap.add_apply,
      sum_add_distrib]
    have : ∀ (B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (l : Fin j),legOp (-B) l Z=-(legOp B l Z) := by
      intro B l
      rw [show -B=(-1:ℝ) • B by simp,legOp_smul]; simp
    simp only [this,sum_neg_distrib]
    abel
  rw [ecs]
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have h1 : ‖∑ l,legOp (rootPert (U-freeRoot n M hν)) l Z‖ ≤ j*rootShiftC ν ε*‖Z‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun l _ => rootPert_leg hc (root_shift_op hν hε hs) l Z).trans ?_
    simp [mul_assoc]
  have h2 : ‖∑ l,legOp (rootPert (freeRoot n M hν-bareRoot ν n M)) l Z‖ ≤ j*(A*m) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun l _ => hf n M l Z (hm l)).trans ?_
    simp
  have h3 : ‖∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖ ≤
      Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖) :=
    (norm_sum_le _ _).trans ((sum_le_sqrt_card _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gr_layer_first hn hu Z)) (Real.sqrt_nonneg _)))
  have := norm_sub_le (∑ l,legOp (rootPert (U-freeRoot n M hν)) l Z+
    ∑ l,legOp (rootPert (freeRoot n M hν-bareRoot ν n M)) l Z) (∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z)
  have := norm_add_le (∑ l,legOp (rootPert (U-freeRoot n M hν)) l Z)
    (∑ l,legOp (rootPert (freeRoot n M hν-bareRoot ν n M)) l Z)
  linarith

end slab

end

end SlabHeat3D.EulerSum
