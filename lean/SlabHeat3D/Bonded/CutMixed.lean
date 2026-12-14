import SlabHeat3D.Bonded.QuarticDeriv
import SlabHeat3D.Bonded.CutFactor

/-! # M3, Lemma st-symbol: the mixed derivative and the quartic comparison

Paper (proof of Lemma st-symbol): "Each step inserts the cumulant of a
local squared bond, and the mixed derivative one more quartic insertion.
... the differences of the kernels and their derivatives are at most
`C exp[-s(dist(i,j)+min(i,n-i))]`".

`∂_t Cov_t(q_i^p q_j, ∑q^4/4) = -U_t(q_i^p q_j, ∑q^4/4, E_S)`; the
three-group function `U` expands into `ursell` terms, whose decay
(`ursell_decay`) is summed over the quartic insertion and the cut bonds.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The three-group connected function of three observables. -/
def urs3 (F G H : Ω → ℝ) : ℝ :=
  (∫ x,F x*G x*H x ∂μ)-(∫ x,F x*G x ∂μ)*(∫ x,H x ∂μ)-(∫ x,F x*H x ∂μ)*(∫ x,G x ∂μ)-
    (∫ x,F x ∂μ)*(∫ x,G x*H x ∂μ)+2*(∫ x,F x ∂μ)*(∫ x,G x ∂μ)*(∫ x,H x ∂μ)

theorem integral_wsum {κ : Type*} (K : Finset κ) (w : κ → ℝ) (f : κ → Ω → ℝ)
    (hf : ∀ k,Integrable (f k) μ) : (∫ x,∑ k ∈ K,w k*f k x ∂μ)=∑ k ∈ K,w k*∫ x,f k x ∂μ := by
  rw [integral_finset_sum _ fun k _ => (hf k).const_mul (w k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

variable {μ}

theorem urs3_sum_mid {κ : Type*} (K : Finset κ) (w : κ → ℝ) (F H : Ω → ℝ) (G : κ → Ω → ℝ)
    (i1 : ∀ k,Integrable (fun x => F x*G k x*H x) μ) (i2 : ∀ k,Integrable (fun x => F x*G k x) μ)
    (i3 : ∀ k,Integrable (G k) μ) (i4 : ∀ k,Integrable (fun x => G k x*H x) μ) :
    urs3 μ F (fun x => ∑ k ∈ K,w k*G k x) H=∑ k ∈ K,w k*urs3 μ F (G k) H := by
  unfold urs3
  have e1 : (fun x => F x*(∑ k ∈ K,w k*G k x)*H x)=fun x => ∑ k ∈ K,w k*(F x*G k x*H x) := by
    funext x; rw [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (fun x => F x*(∑ k ∈ K,w k*G k x))=fun x => ∑ k ∈ K,w k*(F x*G k x) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e4 : (fun x => (∑ k ∈ K,w k*G k x)*H x)=fun x => ∑ k ∈ K,w k*(G k x*H x) := by
    funext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1,e2,e4,integral_wsum μ K w _ i1,integral_wsum μ K w _ i2,integral_wsum μ K w _ i3,
    integral_wsum μ K w _ i4]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem urs3_sum_last {κ : Type*} (K : Finset κ) (w : κ → ℝ) (F G : Ω → ℝ) (H : κ → Ω → ℝ)
    (i1 : ∀ k,Integrable (fun x => F x*G x*H k x) μ) (i2 : ∀ k,Integrable (fun x => F x*H k x) μ)
    (i3 : ∀ k,Integrable (H k) μ) (i4 : ∀ k,Integrable (fun x => G x*H k x) μ) :
    urs3 μ F G (fun x => ∑ k ∈ K,w k*H k x)=∑ k ∈ K,w k*urs3 μ F G (H k) := by
  unfold urs3
  have e1 : (fun x => F x*G x*(∑ k ∈ K,w k*H k x))=fun x => ∑ k ∈ K,w k*(F x*G x*H k x) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (fun x => F x*(∑ k ∈ K,w k*H k x))=fun x => ∑ k ∈ K,w k*(F x*H k x) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e4 : (fun x => G x*(∑ k ∈ K,w k*H k x))=fun x => ∑ k ∈ K,w k*(G x*H k x) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1,e2,e4,integral_wsum μ K w _ i1,integral_wsum μ K w _ i2,integral_wsum μ K w _ i3,
    integral_wsum μ K w _ i4]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "J₀" => Set.Icc (0:ℝ) 1

/-- `Cov_t(Q,A)` along the cut interpolation. -/
def cutQuartCov (S : Finset (Fin n)) (ν g ε t : ℝ) (A : Ph → ℝ) : ℝ :=
  (∫ x,quartE x.1*A x ∂cutLaw S ν g ε t)-(∫ x : Ph,quartE x.1 ∂cutLaw S ν g ε t)*(∫ x,A x ∂cutLaw S ν g ε t)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (S : Finset (Fin n))

include hν hg he in
/-- **The mixed derivative: `∂_t Cov_t(Q,A) = -U_t(A,Q,E_S)`.** -/
theorem cut_quart_cov_deriv {A : Ph → ℝ} (hA : TG A) {h : ℝ} (hh : h ∈ J₀) :
    HasDerivWithinAt (fun t => cutQuartCov S ν g ε t A)
      (-urs3 (cutLaw S ν g ε h) A (fun x => quartE x.1) (fun x => cutEnergy S g x.1)) J₀ h := by
  have hQ : TG (fun x : Ph => quartE x.1) := quartE_growth
  have d1 := cut_observable_deriv hν hg he S (hQ.mul hA) hh
  have d2 := cut_observable_deriv hν hg he S hQ hh
  have d3 := cut_observable_deriv hν hg he S hA hh
  have D := d1.sub (d2.mul d3)
  refine (show HasDerivWithinAt (fun t => cutQuartCov S ν g ε t A) _ J₀ h from D).congr_deriv ?_
  unfold urs3
  set μ := cutLaw (M:=M) S ν g ε h
  have r1 : (∫ x,cutEnergy S g x.1*((fun x : Ph => quartE x.1)*A) x ∂μ)=
      ∫ x,A x*quartE x.1*cutEnergy S g x.1 ∂μ := by congr 1; funext x; simp only [Pi.mul_apply]; ring
  have r2 : (∫ x,((fun x : Ph => quartE x.1)*A) x ∂μ)=∫ x,A x*quartE x.1 ∂μ := by
    congr 1; funext x; simp only [Pi.mul_apply]; ring
  have r3 : (∫ x,cutEnergy S g x.1*quartE x.1 ∂μ)=∫ x,quartE x.1*cutEnergy S g x.1 ∂μ := by
    congr 1; funext x; ring
  have r4 : (∫ x,cutEnergy S g x.1*A x ∂μ)=∫ x,A x*cutEnergy S g x.1 ∂μ := by
    congr 1; funext x; ring
  have r5 : (∫ x,quartE x.1*A x ∂μ)=∫ x,A x*quartE x.1 ∂μ := by congr 1; funext x; ring
  simp only [Pi.mul_apply] at r1 r2 ⊢
  rw [r1,r2,r3,r4]
  ring

end
end SlabHeat3D.Bonded

namespace SlabHeat3D.Bonded
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "d" => slabDistance

/-- Exponential sum over one layer at rate `r`, paying half the rate in
the layer gap. -/
theorem layer_sum_rate (i : I) (l : Fin (n+1)) {r : ℝ} (hr : 0<r) :
    (∑ x : Face M,Real.exp (-r*d i (l,x)))≤Real.exp (-r*layerGap i l/2)*(2*(1+2/r))^3 := by
  have sub : (∑ x : Face M,Real.exp (-(r/2)*d i (l,x)))≤∑ k : I,Real.exp (-(r/2)*d i k) := by
    have inj : Set.InjOn (fun x : Face M => ((l,x) : I)) (univ : Finset (Face M)) :=
      fun x _ y _ h => (Prod.mk.inj h).2
    rw [← Finset.sum_image (f:=fun k : I => Real.exp (-(r/2)*d i k)) inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have tot := slab_exponential_sum i (t:=r/2) (by positivity)
  rw [show 1/(r/2)=2/r by field_simp] at tot
  calc (∑ x : Face M,Real.exp (-r*d i (l,x)))
      ≤ ∑ x : Face M,Real.exp (-r*layerGap i l/2)*Real.exp (-(r/2)*d i (l,x)) :=
        Finset.sum_le_sum fun x _ => by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have := layer_gap_le i l x
          unfold layerGap; nlinarith
    _ = Real.exp (-r*layerGap i l/2)*∑ x : Face M,Real.exp (-(r/2)*d i (l,x)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub.trans tot) (Real.exp_pos _).le

variable [BondWeights n]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable (p : ℕ) (hp : Odd p) (hp4 : p≤4)
local notation "Λ" => staticLaw ν g ε (0 : Field n M) 1
local notation "a" => slabDecayRate ν g
local notation "U" => ursell ν g ε (0 : Field n M) 1 p

include hν hg he in
theorem urs3_ursell (i j z x y : I) :
    urs3 Λ (fun w : Ph => w.1 i^p*w.1 j) (fun w => w.1 z^4) (fun w => w.1 x*w.1 y)=U ![i,j,z,x,y] := by
  have m (T : Finset (Fin 5)) (f : Ph → ℝ)
      (hf : ∀ w,f w=∏ k ∈ T,ursLabels p ![i,j,z,x,y] k w) :
      ursMom ν g ε 0 1 p ![i,j,z,x,y] T=∫ w,f w ∂Λ := by
    unfold ursMom labelMoment; congr 1; funext w; exact (hf w).symm
  have q (T : Finset (Fin 5)) := m T
  simp only [ursLabels,ursDeg] at q
  unfold ursell ursPoly urs3
  rw [q {0,1,2,3,4} (fun w => w.1 i^p*w.1 j*w.1 z^4*(w.1 x*w.1 y)) (fun w => by simp [Finset.prod_insert]; ring),
    q {0,1,2} (fun w => w.1 i^p*w.1 j*w.1 z^4) (fun w => by simp [Finset.prod_insert]; ring),
    q {3,4} (fun w => w.1 x*w.1 y) (fun w => by simp [Finset.prod_insert]),
    q {0,1,3,4} (fun w => w.1 i^p*w.1 j*(w.1 x*w.1 y)) (fun w => by simp [Finset.prod_insert]; ring),
    q {2} (fun w => w.1 z^4) (fun w => by simp),
    q {0,1} (fun w => w.1 i^p*w.1 j) (fun w => by simp [Finset.prod_insert]),
    q {2,3,4} (fun w => w.1 z^4*(w.1 x*w.1 y)) (fun w => by simp [Finset.prod_insert])]

/-- The constant of the mixed derivative. -/
def mixConst (ν g : ℝ) : ℝ :=
  2*g*(ursConst ν g*Real.exp (2*slabDecayRate ν g)*Real.exp (slabDecayRate ν g/12))*
    (2*(1+12/slabDecayRate ν g))^3*(2*(1+24/slabDecayRate ν g))^3

include hν hg he hp hp4 in
/-- **The mixed insertion is end-local and decays in `d(i,j)`.** -/
theorem urs3_cut_bound (S : Finset (Fin n)) (i j : I) :
    |urs3 Λ (fun w : Ph => w.1 i^p*w.1 j) (fun w => quartE w.1) (fun w => cutEnergy S g w.1)|≤
      mixConst ν g*Real.exp (-a*d i j/12)*∑ l ∈ S,Real.exp (-a*layerGap i l.castSucc/24) := by
  have a0 := slab_decay_pos hν hg
  have C0 : 0≤ursConst ν g := by
    unfold ursConst ursSplitConst
    have := slab_green_bound_pos hν hg; have := ursMomBound_ge ν; positivity
  set C' := ursConst ν g*Real.exp (2*a)*Real.exp (a/12)
  have C'0 : 0≤C' := by positivity
  have ti {f : Ph → ℝ} (hf : TG f) : Integrable f Λ := law_integrable hν hg he hf
  have pg (k : I) := phase_position_temperate (n:=n) (M:=M) k
  set A := fun w : Ph => w.1 i^p*w.1 j
  have hA : TG A := ((pg i).pow p).mul (pg j)
  -- the quartic energy as a weighted sum
  have eQ : (fun w : Ph => quartE w.1)=fun w => ∑ z ∈ (univ : Finset I),(1/4:ℝ)*w.1 z^4 := by
    funext w; unfold quartE; exact Finset.sum_congr rfl fun _ _ => by ring
  -- the cut energy as a weighted sum
  let e1 := fun (l : Fin n) (x : Face M) (k : Fin 3) => ![((l.succ,x) : I),(l.succ,x),(l.castSucc,x)] k
  let e2 := fun (l : Fin n) (x : Face M) (k : Fin 3) => ![((l.succ,x) : I),(l.castSucc,x),(l.castSucc,x)] k
  let X := fun (l : Fin n) (x : Face M) (k : Fin 3) (w : Ph) => w.1 (e1 l x k)*w.1 (e2 l x k)
  let cw : Fin 3 → ℝ := ![1,-2,1]
  let H := fun (l : Fin n) (w : Ph) =>
    ∑ x ∈ (univ : Finset (Face M)),(1:ℝ)*∑ k ∈ (univ : Finset (Fin 3)),cw k*X l x k w
  have eE : (fun w : Ph => cutEnergy S g w.1)=fun w => ∑ l ∈ S,(g/2)*H l w := by
    funext w; unfold cutEnergy; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.sum_univ_three,X,cw,e1,e2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]; ring
  have XG (l x k) : TG (X l x k) := (pg _).mul (pg _)
  have HG (l : Fin n) (x : Face M) : TG (fun w : Ph => ∑ k ∈ (univ : Finset (Fin 3)),cw k*X l x k w) :=
    Function.HasTemperateGrowth.sum fun k _ => (Function.HasTemperateGrowth.const _).mul (XG l x k)
  have HG' (l : Fin n) : TG (H l) :=
    Function.HasTemperateGrowth.sum fun x _ => (Function.HasTemperateGrowth.const _).mul (HG l x)
  have Z4 (z : I) : TG (fun w : Ph => (1/4:ℝ)*w.1 z^4) := (Function.HasTemperateGrowth.const _).mul ((pg z).pow 4)
  have Z4' (z : I) : TG (fun w : Ph => w.1 z^4) := (pg z).pow 4
  have QG : TG (fun w : Ph => quartE w.1) := quartE_growth
  -- one squared bond term
  have one (l : Fin n) (x : Face M) (k : Fin 3) :
      urs3 Λ A (fun w => quartE w.1) (X l x k)=
        ∑ z ∈ (univ : Finset I),(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k] := by
    rw [eQ,urs3_sum_mid _ _ _ _ _ (fun z => ti ((hA.mul (Z4' z)).mul (XG l x k)))
      (fun z => ti (hA.mul (Z4' z))) (fun z => ti (Z4' z)) (fun z => ti ((Z4' z).mul (XG l x k)))]
    exact Finset.sum_congr rfl fun z _ => by rw [← urs3_ursell hν hg he p]
  have dist_e (l : Fin n) (x : Face M) (k : Fin 3) : d (e1 l x k) (e2 l x k)≤1 := by
    fin_cases k
    · simp [e1,e2,slab_distance_self]
    · exact bond_ends_close l x
    · simp [e1,e2,slab_distance_self]
  have near_e (l : Fin n) (x : Face M) (k : Fin 3) : d i ((l.castSucc,x) : I)-1≤d i (e1 l x k) := by
    have c := bond_ends_close (n:=n) (M:=M) l x
    fin_cases k
    · have := slab_distance_triangle i ((l.succ,x) : I) (l.castSucc,x); simp [e1]; linarith
    · have := slab_distance_triangle i ((l.succ,x) : I) (l.castSucc,x); simp [e1]; linarith
    · simp [e1]
  have term (z : I) (l : Fin n) (x : Face M) (k : Fin 3) :
      |U ![i,j,z,e1 l x k,e2 l x k]|≤C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*
        Real.exp (-a*d i z/12) := by
    have b := ursell_decay hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ p hp hp4 ![i,j,z,e1 l x k,e2 l x k]
      (by simpa using dist_e l x k)
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons] at b
    refine b.trans ?_
    have ne := near_e l x k
    simp only [C']
    rw [show ursConst ν g*Real.exp (2*a)*Real.exp (a/12)*Real.exp (-a*d i j/12)*
        Real.exp (-a*d i (l.castSucc,x)/12)*Real.exp (-a*d i z/12)=
        ursConst ν g*Real.exp (2*a)*(Real.exp (a/12)*Real.exp (-a*d i j/12)*
        Real.exp (-a*d i (l.castSucc,x)/12)*Real.exp (-a*d i z/12)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  set Zs := (2*(1+12/a))^3
  have zsum : (∑ z ∈ (univ : Finset I),Real.exp (-a*d i z/12))≤Zs := by
    have := slab_exponential_sum i (t:=a/12) (by positivity)
    rw [show 1/(a/12)=12/a by field_simp] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => by congr 1; ring)) this
  have perl (l : Fin n) : |urs3 Λ A (fun w => quartE w.1) (H l)|≤
      4*C'*Real.exp (-a*d i j/12)*Zs*∑ x : Face M,Real.exp (-a*d i (l.castSucc,x)/12) := by
    have e : urs3 Λ A (fun w => quartE w.1) (H l)=
        ∑ x ∈ (univ : Finset (Face M)),(1:ℝ)*∑ k ∈ (univ : Finset (Fin 3)),cw k*
          ∑ z ∈ (univ : Finset I),(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k] := by
      rw [urs3_sum_last _ _ _ _ _ (fun x => ti ((hA.mul QG).mul (HG l x))) (fun x => ti (hA.mul (HG l x)))
        (fun x => ti (HG l x)) (fun x => ti (QG.mul (HG l x)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [urs3_sum_last _ _ _ _ _ (fun k => ti ((hA.mul QG).mul (XG l x k))) (fun k => ti (hA.mul (XG l x k)))
        (fun k => ti (XG l x k)) (fun k => ti (QG.mul (XG l x k)))]
      congr 1; exact Finset.sum_congr rfl fun k _ => by rw [one]
    rw [e]
    have cwb : ∀ k,|cw k|≤2 := fun k => by fin_cases k <;> simp [cw] <;> norm_num
    have zt (x : Face M) (k : Fin 3) : |∑ z ∈ (univ : Finset I),(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k]|≤
        (1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*Zs) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z ∈ (univ : Finset I),|(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k]|
          ≤ ∑ z ∈ (univ : Finset I),(1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*
              Real.exp (-a*d i z/12)) := Finset.sum_le_sum fun z _ => by
            rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
            exact mul_le_mul_of_nonneg_left (term z l x k) (by norm_num)
        _ = (1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12))*
              ∑ z ∈ (univ : Finset I),Real.exp (-a*d i z/12) := by rw [Finset.mul_sum]; ring_nf
        _ ≤ _ := by
            rw [show (1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*Zs)=
              (1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12))*Zs by ring]
            exact mul_le_mul_of_nonneg_left zsum (by positivity)
    have kt (x : Face M) : |∑ k ∈ (univ : Finset (Fin 3)),cw k*
        ∑ z ∈ (univ : Finset I),(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k]|≤
        4*C'*Real.exp (-a*d i j/12)*Zs*Real.exp (-a*d i (l.castSucc,x)/12) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hk (k : Fin 3) : |cw k*∑ z ∈ (univ : Finset I),(1/4:ℝ)*U ![i,j,z,e1 l x k,e2 l x k]|≤
          |cw k| *((1/4)*(C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*Zs)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (zt x k) (abs_nonneg _)
      refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
      rw [← Finset.sum_mul]
      have : ∑ k ∈ (univ : Finset (Fin 3)),|cw k|=4 := by simp [Fin.sum_univ_three,cw]; norm_num
      rw [this]
      have : 0≤C'*Real.exp (-a*d i j/12)*Real.exp (-a*d i (l.castSucc,x)/12)*Zs := by positivity
      nlinarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [one_mul]
    refine (Finset.sum_le_sum fun x _ => kt x).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
  -- the cut bonds
  rw [eE,urs3_sum_last _ _ _ _ _ (fun l => ti ((hA.mul QG).mul (HG' l))) (fun l => ti (hA.mul (HG' l)))
    (fun l => ti (HG' l)) (fun l => ti (QG.mul (HG' l)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hl (l : Fin n) : |(g/2)*urs3 Λ A (fun w => quartE w.1) (H l)|≤
      (g/2)*(4*C'*Real.exp (-a*d i j/12)*Zs*(Real.exp (-a*layerGap i l.castSucc/24)*(2*(1+24/a))^3)) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤g/2)]
    refine mul_le_mul_of_nonneg_left ((perl l).trans ?_) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := layer_sum_rate (M:=M) i l.castSucc (r:=a/12) (by positivity)
    rw [show 2/(a/12)=24/a by field_simp; norm_num] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by congr 1; ring)) (this.trans (le_of_eq ?_))
    rw [show -(a/12)*layerGap i l.castSucc/2=-a*layerGap i l.castSucc/24 by ring]
  refine (Finset.sum_le_sum fun l _ => hl l).trans (le_of_eq ?_)
  unfold mixConst
  simp only [C',Zs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end
end SlabHeat3D.Bonded

namespace SlabHeat3D.Bonded
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "J₀" => Set.Icc (0:ℝ) 1

/-- **Integrating the mixed derivative over the cut strength.** -/
theorem cut_quart_comparison {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) {p : ℕ} (hp : Odd p)
    (hp4 : p≤4) (S : Finset (Fin n)) (i j : I) :
    |cutQuartCov S ν g ε 1 (fun w : Ph => w.1 i^p*w.1 j)-cutQuartCov S ν g ε 0 (fun w : Ph => w.1 i^p*w.1 j)|≤
      mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
        ∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap i l.castSucc/24) := by
  have hA : Function.HasTemperateGrowth (fun w : Ph => w.1 i^p*w.1 j) :=
    ((phase_position_temperate i).pow p).mul (phase_position_temperate j)
  have der (t : ℝ) (ht : t ∈ J₀) := cut_quart_cov_deriv hν hg he S hA ht
  have bd (t : ℝ) : ‖-urs3 (cutLaw S ν g ε t) (fun w : Ph => w.1 i^p*w.1 j) (fun x => quartE x.1)
      (fun x => cutEnergy S g x.1)‖≤mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
        ∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap i l.castSucc/24) := by
    rw [norm_neg,Real.norm_eq_abs]
    exact @urs3_cut_bound n M _ (cutBonds S t) ν g ε hν hg he p hp hp4 S i j
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun t => cutQuartCov S ν g ε t (fun w : Ph => w.1 i^p*w.1 j)) der (fun t _ => bd t) 1 ⟨zero_le_one,le_rfl⟩
  simpa [Real.norm_eq_abs] using this

variable {N L : ℕ}

/-- The slab-minus-column moment as a function of the quartic coefficient. -/
def quartGap (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g : ℝ) (p : ℕ) (i j : Site N M) (e : ℝ) : ℝ :=
  (∫ x,x.1 (slabSite hLN i)^p*x.1 (slabSite hLN j) ∂SlabHeat3D.gibbs n M ν g e)-
    ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g e

/-- **Lemma st-symbol, the derivative in the quartic coefficient.** The
`ε`-derivative of the slab-minus-column moment `μ[q_i^p q_j]` (`p=1`:
`Σ`; `p=3`: `N₃`) is end-bounded, uniformly in `0≤ε≤1`, the column, the
slab, the period and the position of the slab. -/
theorem slab_column_quartic_deriv {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {p : ℕ} (hp : Odd p) (hp4 : p≤4)
    (hLN : L+N≤n) (i j : Site N M) {ε : ℝ} (he : ε ∈ J₀) :
    ∃ D,HasDerivWithinAt (quartGap hLN M ν g p i j) D J₀ ε ∧
      |D|≤2*mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
        Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24) := by
  set S := cutSet L N n
  let A := fun w : Ph => w.1 (slabSite hLN i)^p*w.1 (slabSite hLN j)
  have hA : Function.HasTemperateGrowth A :=
    ((phase_position_temperate _).pow p).mul (phase_position_temperate _)
  have e1 (e : ℝ) : (∫ x,A x ∂SlabHeat3D.gibbs n M ν g e)=∫ x,A x ∂cutLaw S ν g e 1 := by
    rw [cut_one_law]
  have e0 (e : ℝ) (h0 : 0≤e) : (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g e)=∫ x,A x ∂cutLaw S ν g e 0 := by
    rw [← cut_zero_slab hν hg h0 hLN (fun u => u.1 i^p*u.1 j)]
    simp only [split_apply_fst_q,A]
    rfl
  have d1 := @quart_observable_deriv n M _ (cutBonds S 1) ν g hν hg A hA ε he
  have d0 := @quart_observable_deriv n M _ (cutBonds S 0) ν g hν hg A hA ε he
  have hq (e : ℝ) (h0 : 0≤e) : quartGap hLN M ν g p i j e=(∫ x,A x ∂cutLaw S ν g e 1)-∫ x,A x ∂cutLaw S ν g e 0 := by
    unfold quartGap; rw [← e1,← e0 e h0]
  refine ⟨_,(d1.sub d0).congr (fun e he' => hq e he'.1) (hq ε he.1),?_⟩
  · have k := cut_quart_comparison hν hg he.1 hp hp4 S (slabSite hLN i) (slabSite hLN j)
    have g2 := cut_gap_sum (a:=slabDecayRate ν g/4) (by have := slab_decay_pos hν hg; positivity) hLN i
    have m0 : 0≤mixConst ν g := by
      unfold mixConst ursConst ursSplitConst
      have := slab_green_bound_pos hν hg; have := ursMomBound_ge ν; have := slab_decay_pos hν hg
      positivity
    rw [slab_distance_embed] at k
    refine le_trans (le_of_eq ?_) (k.trans ?_)
    · unfold cutQuartCov cutLaw; rw [← abs_neg]; congr 1; ring
    have g2' : (∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap (slabSite hLN i) l.castSucc/24))≤
        2*Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => by congr 1; ring)) (g2.trans (le_of_eq ?_))
      congr 2; ring
    calc mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
          ∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap (slabSite hLN i) l.castSucc/24)
        ≤ mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
          (2*Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24)) :=
          mul_le_mul_of_nonneg_left g2' (by positivity)
      _ = _ := by ring

end
end SlabHeat3D.Bonded
