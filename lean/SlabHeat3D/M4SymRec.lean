import SlabHeat3D.M4DescentRec

/-!
# M4: the test tensors are slot-symmetric

growing.tex works with symmetric tensors throughout (the rise `𝖱=-(d+1)Sym∘Ins∘Sym`).
Here: a slot permutation commutes with `𝖢` (it relabels the legs, `permL_legOp`), with
`(gr-P)` (`permL_grP`, through the product form `termOp_genFlow`), and the rise is
symmetric (`slot_raise_symmetric`); so every `Z_{i,l}(r)` of the recursion is symmetric
when the source `S` is (`rec_slab_symm`).
-/

namespace SlabHeat3D
open Finset Function
namespace Tensor
variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}

/-- The permutation `X ↦ X(·∘p)` of the slots. -/
noncomputable def permL (p : Equiv.Perm (Fin m)) : Ten J m →L[ℝ] Ten J m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 (fun t => X.ofLp (slotPerm p t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem permL_apply (p : Equiv.Perm (Fin m)) (X : Ten J m) (t : Fin m → J) :
    (permL p X).ofLp t=X.ofLp (slotPerm p t) := rfl

theorem permL_legOp (N : Matrix J J ℝ) (r : Fin m) (p : Equiv.Perm (Fin m)) :
    permL p ∘L legOp N r=legOp N (p r) ∘L permL p := by
  ext X t
  simp only [ContinuousLinearMap.comp_apply,permL_apply,legOp_apply]
  have e : ∀ y,update (t ∘ p) r y=update t (p r) y ∘ p := fun y => by
    funext k
    simp only [comp_apply]
    by_cases hk : k=r
    · subst hk; simp
    · rw [update_of_ne hk,update_of_ne (fun e => hk (p.injective e))]; rfl
  simp only [slotPerm,Equiv.coe_fn_mk,comp_apply,e]

theorem permL_cSum (N : Matrix J J ℝ) (p : Equiv.Perm (Fin m)) :
    Commute (permL p) (cSum (j:=m) N) := by
  change permL p ∘L cSum N=cSum N ∘L permL p
  unfold cSum
  rw [ContinuousLinearMap.comp_finset_sum,ContinuousLinearMap.finset_sum_comp]
  simp_rw [permL_legOp]
  exact (Equiv.sum_comp p (fun r => legOp N r ∘L permL p))

theorem genFlow_perm (Φs : Fin m → Matrix J J ℝ) (X : (Fin m → J) → ℝ) (p : Equiv.Perm (Fin m))
    (t : Fin m → J) :
    genFlow Φs X (slotPerm p t)=genFlow (fun k => Φs (p.symm k)) (fun s => X (slotPerm p s)) t := by
  simp only [genFlow]
  rw [← (slotPerm (J:=J) p).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  simp only [slotPerm,Equiv.coe_fn_mk,comp_apply]
  rw [← Equiv.prod_comp p (fun k => Φs (p.symm k) (t k) (s k))]
  simp

theorem list_genFlow (Φ : Fin m → Matrix J J ℝ) (L : List (Fin m)) (hL : L.Nodup)
    (Ψ : Fin m → Matrix J J ℝ) (X : Ten J m) :
    ((L.map fun l => legOp (Φ l) l).prod (WithLp.toLp 2 (genFlow Ψ X.ofLp))).ofLp=
      genFlow (fun k => if k ∈ L then Φ k*Ψ k else Ψ k) X.ofLp := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply]
    have e : (L.map fun l => legOp (Φ l) l).prod (WithLp.toLp 2 (genFlow Ψ X.ofLp))=
        WithLp.toLp 2 (genFlow (fun k => if k ∈ L then Φ k*Ψ k else Ψ k) X.ofLp) := by
      rw [← ih hL.2]
    rw [e,legOp_genFlow]
    congr 1
    funext k
    by_cases hk : k=l
    · subst hk; simp [hL.1]
    · rw [update_of_ne hk]; simp [hk]

end Tensor

section grP
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
open Tensor

theorem termOp_genFlow (U : Matrix I I ℝ) (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i : Fin j) (X : Ten J j) :
    (termOp U H τ z i X).ofLp=genFlow (termMat U H τ z i) X.ofLp := by
  have h := list_genFlow (termMat U H τ z i) (List.finRange j) (List.nodup_finRange j) (fun _ => 1) X
  rw [genFlow_one] at h
  unfold termOp
  rw [show X=WithLp.toLp 2 X.ofLp from rfl,h]
  simp

theorem permL_grP {ι : Type*} [Fintype ι] (U : Matrix I I ℝ) (H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {j : ℕ} (p : Equiv.Perm (Fin j)) : Commute (permL p) (grP U H a τ z j) := by
  change permL p ∘L grP U H a τ z j=grP U H a τ z j ∘L permL p
  ext X t
  simp only [ContinuousLinearMap.comp_apply,permL_apply,grP,ContinuousLinearMap.coe_sum',
    Finset.sum_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply,WithLp.ofLp_sum,WithLp.ofLp_smul,
    PiLp.smul_apply,smul_eq_mul,termOp_genFlow,genFlow_perm]
  conv_rhs => rw [← Equiv.sum_comp p]
  refine sum_congr rfl fun i _ => sum_congr rfl fun ν _ => ?_
  congr 2
  funext k
  simp only [termMat,Equiv.symm_apply_eq]

end grP

theorem duh_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A T : V →L[ℝ] V) (hc : Commute T A) {f : ℝ → V} (hf : Continuous f) (r : ℝ) :
    T (FiniteMin.duh A f r)=FiniteMin.duh A (fun u => T (f u)) r := by
  rw [FiniteMin.duh_eq _ hf,FiniteMin.duh_eq (f:=fun u => T (f u)) _ (T.continuous.comp hf)]
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • A) :=
    (FiniteMin.exp_cont _).comp (continuous_const.sub continuous_id)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ ((ce.clm_apply hf).intervalIntegrable 0 r)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h : Commute T (NormedSpace.exp ((r-u) • A)) := (hc.smul_right _).exp_right
  change (T * NormedSpace.exp ((r-u) • A)) (f u)=(NormedSpace.exp ((r-u) • A) * T) (f u)
  rw [h.eq]

theorem levelZ_fix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A Pc T : V →L[ℝ] V) (b0 : ℝ) (hA : Commute T A) (hP : Commute T Pc) {g : ℕ → ℝ → V}
    (hg : ∀ l,Continuous (g l)) (hfix : ∀ l r,T (g l r)=g l r) :
    ∀ l r,T (FiniteMin.levelZ A Pc b0 g l r)=FiniteMin.levelZ A Pc b0 g l r
  | 0,r => by
    change T (FiniteMin.duh A (g 0) r)=FiniteMin.duh A (g 0) r
    rw [duh_comm A T hA (hg 0)]
    simp_rw [hfix]
  | l+1,r => by
    change T (FiniteMin.duh A (fun r => g (l+1) r+b0 • Pc (FiniteMin.levelZ A Pc b0 g l r)) r)=
      FiniteMin.duh A (fun r => g (l+1) r+b0 • Pc (FiniteMin.levelZ A Pc b0 g l r)) r
    rw [duh_comm A T hA (f:=fun r => g (l+1) r+b0 • Pc (FiniteMin.levelZ A Pc b0 g l r)) ((hg (l+1)).add ((Pc.continuous.comp
      (FiniteMin.levelZ_cont A Pc b0 hg l)).const_smul b0))]
    congr 1
    funext u
    rw [map_add,map_smul,← ContinuousLinearMap.mul_apply T Pc,hP.eq,ContinuousLinearMap.mul_apply,
      levelZ_fix A Pc T b0 hA hP hg hfix l u,hfix]

theorem commute_level {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T X : V →L[ℝ] V) (h : Commute T X) (nn s : ℝ) : Commute T (nn • X-s • 1) :=
  (h.smul_right _).sub_right ((Commute.one_right _).smul_right _)

section slab
variable {n M : ℕ} [NeZero M]
open Tensor Matrix

theorem permL_rise (Ainv : Matrix (Site n M) (Site n M) ℝ) (d : ℕ) (p : Equiv.Perm (Fin (d+3)))
    (x : Ten (SlabCoord (Site n M)) (d+1)) : permL p (riseL Ainv d x)=riseL Ainv d x := by
  ext t
  exact slot_raise_symmetric Ainv x.ofLp p t

/-- **Every `Z_{i,l}(r)` is slot-symmetric** when the source `S` is. -/
theorem rec_slab_symm (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (sc : ℕ → ℝ)
    {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (S0 : Ten (SlabCoord (Site n M)) 4) (hS : ∀ p,permL p S0=S0) (i l : ℕ) (r : ℝ)
    (p : Equiv.Perm (Fin (2*i+4))) :
    permL p (recSlab U Ainv ε b0 H sc a τ z χ S0 i l r)=recSlab U Ainv ε b0 H sc a τ z χ S0 i l r := by
  have hA : ∀ k (q : Equiv.Perm (Fin (2*k+4))),Commute (permL q)
      ((n:ℝ) • cSum (j:=2*k+4) (energyDriftMatrix U)ᵀ-sc k • 1) := fun k q =>
    commute_level _ _ (permL_cSum _ q) _ _
  cases i with
  | zero =>
    have key := levelZ_fix (V:=Ten (SlabCoord (Site n M)) (2*0+4)) _ _ (permL p) b0 (hA 0 p)
      (permL_grP U H a τ z p) (g:=fun l => if l=0 then (fun r => χ r • S0) else 0) (fun l => ?_)
      (fun l r => ?_) l r
    · exact key
    · beta_reduce; split_ifs
      · exact hχ.smul continuous_const
      · exact continuous_const
    · beta_reduce; split_ifs
      · show permL p (χ r • S0)=χ r • S0
        rw [map_smul,hS]
      · show permL p 0=0
        exact map_zero _
  | succ i =>
    have key := levelZ_fix (V:=Ten (SlabCoord (Site n M)) (2*(i+1)+4)) _ _ (permL p) b0 (hA (i+1) p)
      (permL_grP U H a τ z p)
      (g:=fun l r => (((n:ℝ)*ε) • riseL Ainv (2*i+3)) (recSlab U Ainv ε b0 H sc a τ z χ S0 i l r))
      (fun l => ((((n:ℝ)*ε) • riseL Ainv (2*i+3)).continuous.comp
        (rec_slab_cont U Ainv ε b0 H sc a τ z S0 hχ i l))) (fun l r => ?_) l r
    · exact key
    · show permL p (((n:ℝ)*ε) • riseL Ainv (2*i+3) (recSlab U Ainv ε b0 H sc a τ z χ S0 i l r))=_
      rw [map_smul]
      exact congrArg (((n:ℝ)*ε) • ·) (permL_rise Ainv (2*i+3) p _)

end slab

end SlabHeat3D
