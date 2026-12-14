import SlabHeat3D.Bonded.CutCovariance
import SlabHeat3D.SlabExponentialSum

/-! # M3, Lemma st-symbol: the derivative in the cut strength is end-local

The covariance of `q_iq_j` with the cut bond energy `E_S` is a sum over
the cut bonds and the transverse positions of connected four-point
functions. Each pays `exp(-a(d(i,j)+d(i,cut site))/3)` by
`four_connected_bound`; the transverse sum costs a lattice constant and
half of the exponent, leaving
`|Cov(q_iq_j,E_S)| ≤ K e^{-a d(i,j)/3} ∑_{j'∈S} e^{-a·|layer(i)-j'|/6}`,
uniformly in the bond weights, the slab size and the period.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "d" => slabDistance

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "a" => slabDecayRate ν g
local notation "P" => splitConst ν g
local notation "Λ" => staticLaw ν g ε (0 : Field n M) 1
variable (p : ℕ) (hp : Odd p) (hp4 : p≤4)
local notation "V" => fourConnected ν g ε (0 : Field n M) 1 p

omit [BondWeights n] in
theorem mono_growth (s : Finset I) : TG (fun x : Ph => ∏ k ∈ s,x.1 k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Function.HasTemperateGrowth.const (1:ℝ)
  | insert k s hk ih => simpa [Finset.prod_insert hk] using (phase_position_temperate k).mul ih

omit [BondWeights n] in
theorem pos_growth (i : I) : TG (fun x : Ph => x.1 i) := phase_position_temperate i

include hν hg he in
theorem law_integrable {f : Ph → ℝ} (hf : TG f) : Integrable f Λ :=
  static_integrable hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ hf

theorem fourConnected_eq (i j x y : I) :
    V ![i,j,x,y]=(∫ z,z.1 i^p*z.1 j*z.1 x*z.1 y ∂Λ)-(∫ z,z.1 i^p*z.1 j ∂Λ)*(∫ z,z.1 x*z.1 y ∂Λ) := by
  unfold fourConnected fourMom labelMoment posLabels
  simp [Fin.prod_univ_four,Finset.prod_insert]

include hν hg he in
/-- One cut bond: the covariance with `(q_b-q_c)^2` in terms of `V`. -/
theorem bond_cov_eq (i j b c : I) :
    (∫ z,(z.1 b-z.1 c)^2*(z.1 i^p*z.1 j) ∂Λ)-(∫ z,(z.1 b-z.1 c)^2 ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)=
      V ![i,j,b,b]-2*V ![i,j,b,c]+V ![i,j,c,c] := by
  simp only [fourConnected_eq]
  have I1 : Integrable (fun z : Ph => z.1 i^p*z.1 j*z.1 b*z.1 b) Λ :=
    law_integrable hν hg he (((((pos_growth i).pow p).mul (pos_growth j)).mul (pos_growth b)).mul (pos_growth b))
  have I2 : Integrable (fun z : Ph => z.1 i^p*z.1 j*z.1 b*z.1 c) Λ :=
    law_integrable hν hg he (((((pos_growth i).pow p).mul (pos_growth j)).mul (pos_growth b)).mul (pos_growth c))
  have I3 : Integrable (fun z : Ph => z.1 i^p*z.1 j*z.1 c*z.1 c) Λ :=
    law_integrable hν hg he (((((pos_growth i).pow p).mul (pos_growth j)).mul (pos_growth c)).mul (pos_growth c))
  have J1 : Integrable (fun z : Ph => z.1 b*z.1 b) Λ :=
    law_integrable hν hg he ((pos_growth b).mul (pos_growth b))
  have J2 : Integrable (fun z : Ph => z.1 b*z.1 c) Λ :=
    law_integrable hν hg he ((pos_growth b).mul (pos_growth c))
  have J3 : Integrable (fun z : Ph => z.1 c*z.1 c) Λ :=
    law_integrable hν hg he ((pos_growth c).mul (pos_growth c))
  have lin3 (A B C : Ph → ℝ) (hA : Integrable A Λ) (hB : Integrable B Λ) (hC : Integrable C Λ) :
      (∫ z,A z-2*B z+C z ∂Λ)=(∫ z,A z ∂Λ)-2*(∫ z,B z ∂Λ)+∫ z,C z ∂Λ := by
    have k := integral_add (hA.sub (hB.const_mul 2)) hC
    simp only [Pi.sub_apply] at k
    rw [k,integral_sub hA (hB.const_mul 2),integral_const_mul]
  have e1 : (fun z : Ph => (z.1 b-z.1 c)^2*(z.1 i^p*z.1 j))=
      fun z => z.1 i^p*z.1 j*z.1 b*z.1 b-2*(z.1 i^p*z.1 j*z.1 b*z.1 c)+z.1 i^p*z.1 j*z.1 c*z.1 c := by
    funext z; ring
  have e2 : (fun z : Ph => (z.1 b-z.1 c)^2)=fun z => z.1 b*z.1 b-2*(z.1 b*z.1 c)+z.1 c*z.1 c := by
    funext z; ring
  rw [e1,e2,lin3 _ _ _ I1 I2 I3,lin3 _ _ _ J1 J2 J3]
  ring

omit [BondWeights n] in
/-- The normal neighbours `b=(j+1,a)` and `c=(j,a)` are one step apart. -/
theorem bond_ends_close (j : Fin n) (x : Face M) :
    d ((j.succ,x) : I) (j.castSucc,x)≤1 := by
  have := slab_bond_step (n:=n) (M:=M) (.inl (j,x))
  simp only [slabBondEnds] at this
  unfold slabDistance; rw [slab_steps_symm]; exact_mod_cast this

omit [BondWeights n] in
/-- The cut-bond constant. -/
def cutConst (ν g : ℝ) : ℝ :=
  2*g*(splitConst ν g*(1+splitConst ν g)*Real.exp (slabDecayRate ν g/3))*
    Real.exp (slabDecayRate ν g/3)*(2*(1+6/slabDecayRate ν g))^3

include hν hg he hp hp4 in
theorem bond_term_bound (i j : I) (b c : I) (hbc : d b c≤1) :
    |V ![i,j,b,b]-2*V ![i,j,b,c]+V ![i,j,c,c]|≤
      4*(P*(1+P)*Real.exp (a/3))*Real.exp (a/3)*Real.exp (-a*(d i j+d i c)/3) := by
  have P0 := splitConst_nonneg hν hg
  have a0 := (slab_decay_pos hν hg).le
  set Q := P*(1+P)*Real.exp (a/3)
  have Q0 : 0≤Q := by positivity
  have tri := slab_distance_triangle (n:=n) (M:=M)
  have dib : d i c-1≤d i b := by have := tri i b c; linarith
  have shift (x y : I) (hx : d i c-1≤d i x) (hy : d i c-1≤d i y) (hxy : d x y≤1) :
      |V ![i,j,x,y]|≤Q*Real.exp (a/3)*Real.exp (-a*(d i j+d i c)/3) := by
    have k := four_connected_bound hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ p hp hp4 ![i,j,x,y]
      (by simpa using hxy)
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons] at k
    refine k.trans ?_
    rw [mul_assoc Q,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ Q0
    apply Real.exp_le_exp.mpr
    have := le_min hx hy
    nlinarith
  have z : ∀ x : I,d x x≤1 := fun x => by rw [slab_distance_self]; norm_num
  have h1 := shift b b dib dib (z b)
  have h2' := shift b c dib (by linarith) hbc
  have h3 := shift c c (by linarith) (by linarith) (z c)
  calc |V ![i,j,b,b]-2*V ![i,j,b,c]+V ![i,j,c,c]|
      ≤ |V ![i,j,b,b]|+2*|V ![i,j,b,c]|+|V ![i,j,c,c]| := by
        have := abs_add_le (V ![i,j,b,b]-2*V ![i,j,b,c]) (V ![i,j,c,c])
        have := abs_sub (V ![i,j,b,b]) (2*V ![i,j,b,c])
        rw [abs_mul,abs_two] at this
        linarith
    _ ≤ _ := by linarith

omit [BondWeights n] in
/-- The distance to a site of layer `l` is at least the layer gap. -/
theorem layer_gap_le (i : I) (l : Fin (n+1)) (x : Face M) :
    (((l.val:ℤ)-i.1.val).natAbs:ℝ)≤d i (l,x) := by
  unfold slabDistance slabSteps
  push_cast
  have := Nat.cast_nonneg (α:=ℝ) ((x.1-i.2.1).valMinAbs.natAbs)
  have := Nat.cast_nonneg (α:=ℝ) ((x.2-i.2.2).valMinAbs.natAbs)
  simp only [Int.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast] at *
  linarith

omit [BondWeights n] in
include hν hg in
theorem layer_sum (i : I) (l : Fin (n+1)) :
    (∑ x : Face M,Real.exp (-a*(d i (l,x))/3))≤
      Real.exp (-a*(((l.val:ℤ)-i.1.val).natAbs:ℝ)/6)*(2*(1+6/a))^3 := by
  have a0 := slab_decay_pos hν hg
  have sub : (∑ x : Face M,Real.exp (-(a/6)*d i (l,x)))≤∑ k : I,Real.exp (-(a/6)*d i k) := by
    have inj : Set.InjOn (fun x : Face M => ((l,x) : I)) (univ : Finset (Face M)) :=
      fun x _ y _ h => (Prod.mk.inj h).2
    rw [← Finset.sum_image (f:=fun k : I => Real.exp (-(a/6)*d i k)) inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have tot := slab_exponential_sum i (t:=a/6) (by positivity)
  rw [show 1/(a/6)=6/a by field_simp] at tot
  calc (∑ x : Face M,Real.exp (-a*(d i (l,x))/3))
      ≤ ∑ x : Face M,Real.exp (-a*(((l.val:ℤ)-i.1.val).natAbs:ℝ)/6)*Real.exp (-(a/6)*d i (l,x)) :=
        Finset.sum_le_sum fun x _ => by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have := layer_gap_le i l x
          nlinarith
    _ = Real.exp (-a*(((l.val:ℤ)-i.1.val).natAbs:ℝ)/6)*∑ x : Face M,Real.exp (-(a/6)*d i (l,x)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub.trans tot) (Real.exp_pos _).le

omit [BondWeights n] in
/-- Layer gap of `i` to layer `l`. -/
def layerGap (i : I) (l : Fin (n+1)) : ℝ := (((l.val:ℤ)-i.1.val).natAbs:ℝ)

include hν hg he hp hp4 in
/-- **The inserted cut-bond covariance is end-local and decays in `d(i,j)`.** -/
theorem cut_cov_bound (S : Finset (Fin n)) (i j : I) :
    |(∫ z,cutEnergy S g z.1*(z.1 i^p*z.1 j) ∂Λ)-(∫ z,cutEnergy S g z.1 ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)|≤
      cutConst ν g*Real.exp (-a*d i j/3)*∑ l ∈ S,Real.exp (-a*layerGap i l.castSucc/6) := by
  have P0 := splitConst_nonneg hν hg
  have a0 := slab_decay_pos hν hg
  set Q := P*(1+P)*Real.exp (a/3)
  have Q0 : 0≤Q := by positivity
  let X := fun (l : Fin n) (x : Face M) (z : Ph) => (z.1 (l.succ,x)-z.1 (l.castSucc,x))^2
  have XG (l : Fin n) (x : Face M) : TG (X l x) :=
    ((pos_growth _).sub (pos_growth _)).pow 2
  have fG : TG (fun z : Ph => z.1 i^p*z.1 j) := ((pos_growth i).pow p).mul (pos_growth j)
  have iX (l x) := law_integrable hν hg he (XG l x)
  have iXf (l : Fin n) (x : Face M) : Integrable (fun z => X l x z*(z.1 i^p*z.1 j)) Λ :=
    law_integrable hν hg he ((XG l x).mul fG)
  have eE : (fun z : Ph => cutEnergy S g z.1)=fun z => g/2*∑ l ∈ S,∑ x : Face M,X l x z := rfl
  have eEf : (fun z : Ph => cutEnergy S g z.1*(z.1 i^p*z.1 j))=
      fun z => g/2*∑ l ∈ S,∑ x : Face M,X l x z*(z.1 i^p*z.1 j) := by
    funext z; simp only [cutEnergy,X,Finset.sum_mul,mul_assoc]
  have int1 : (∫ z,cutEnergy S g z.1 ∂Λ)=g/2*∑ l ∈ S,∑ x : Face M,∫ z,X l x z ∂Λ := by
    rw [eE,integral_const_mul,integral_finset_sum _ (fun l _ => integrable_finset_sum _ fun x _ => iX l x)]
    congr 1; exact Finset.sum_congr rfl fun l _ => integral_finset_sum _ fun x _ => iX l x
  have int2 : (∫ z,cutEnergy S g z.1*(z.1 i^p*z.1 j) ∂Λ)=
      g/2*∑ l ∈ S,∑ x : Face M,∫ z,X l x z*(z.1 i^p*z.1 j) ∂Λ := by
    rw [eEf,integral_const_mul,integral_finset_sum _ (fun l _ => integrable_finset_sum _ fun x _ => iXf l x)]
    congr 1; exact Finset.sum_congr rfl fun l _ => integral_finset_sum _ fun x _ => iXf l x
  rw [int1,int2]
  have split : g/2*(∑ l ∈ S,∑ x : Face M,∫ z,X l x z*(z.1 i^p*z.1 j) ∂Λ)-
      g/2*(∑ l ∈ S,∑ x : Face M,∫ z,X l x z ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)=
      g/2*∑ l ∈ S,∑ x : Face M,((∫ z,X l x z*(z.1 i^p*z.1 j) ∂Λ)-(∫ z,X l x z ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)) := by
    simp only [Finset.sum_mul,Finset.sum_sub_distrib,mul_sub,mul_assoc]
  rw [split,abs_mul,abs_of_nonneg (by positivity : 0≤g/2)]
  have term (l : Fin n) (x : Face M) :
      |(∫ z,X l x z*(z.1 i^p*z.1 j) ∂Λ)-(∫ z,X l x z ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)|≤
        4*Q*Real.exp (a/3)*Real.exp (-a*d i j/3)*Real.exp (-a*(d i (l.castSucc,x))/3) := by
    have e := bond_cov_eq hν hg he p i j (l.succ,x) (l.castSucc,x)
    have b := bond_term_bound hν hg he p hp hp4 i j (l.succ,x) (l.castSucc,x) (bond_ends_close l x)
    change |(∫ z,(z.1 (l.succ,x)-z.1 (l.castSucc,x))^2*(z.1 i^p*z.1 j) ∂Λ)-
      (∫ z,(z.1 (l.succ,x)-z.1 (l.castSucc,x))^2 ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ)|≤_
    rw [e]; refine b.trans (le_of_eq ?_)
    rw [show -a*(d i j+d i (l.castSucc,x))/3=-a*d i j/3+-a*d i (l.castSucc,x)/3 by ring,Real.exp_add]
    ring
  have lay (l : Fin n) := layer_sum hν hg i l.castSucc
  calc g/2*|∑ l ∈ S,∑ x : Face M,((∫ z,X l x z*(z.1 i^p*z.1 j) ∂Λ)-(∫ z,X l x z ∂Λ)*(∫ z,z.1 i^p*z.1 j ∂Λ))|
      ≤ g/2*∑ l ∈ S,∑ x : Face M,4*Q*Real.exp (a/3)*Real.exp (-a*d i j/3)*
          Real.exp (-a*(d i (l.castSucc,x))/3) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => term l x))
    _ = 2*g*Q*Real.exp (a/3)*Real.exp (-a*d i j/3)*
          ∑ l ∈ S,∑ x : Face M,Real.exp (-a*(d i (l.castSucc,x))/3) := by
        simp only [← Finset.mul_sum]; ring
    _ ≤ 2*g*Q*Real.exp (a/3)*Real.exp (-a*d i j/3)*
          ∑ l ∈ S,Real.exp (-a*layerGap i l.castSucc/6)*(2*(1+6/a))^3 := by
        gcongr with l _
        exact lay l
    _ = _ := by
        unfold cutConst
        simp only [← Finset.sum_mul]
        ring

end
end SlabHeat3D.Bonded

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "d" => slabDistance

/-- **Cutting the bonds of `S` changes `μ[q_iq_j]` by an end-local amount.** -/
theorem cut_comparison {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) {p : ℕ} (hp : Odd p) (hp4 : p≤4)
    (S : Finset (Fin n)) (i j : I) :
    |(∫ z,z.1 i^p*z.1 j ∂cutLaw S ν g ε 1)-(∫ z,z.1 i^p*z.1 j ∂cutLaw S ν g ε 0)|≤
      cutConst ν g*Real.exp (-slabDecayRate ν g*d i j/3)*
        ∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap i l.castSucc/6) := by
  set C := cutConst ν g*Real.exp (-slabDecayRate ν g*d i j/3)*
    ∑ l ∈ S,Real.exp (-slabDecayRate ν g*layerGap i l.castSucc/6)
  have fG : Function.HasTemperateGrowth (fun z : Ph => z.1 i^p*z.1 j) :=
    ((pos_growth i).pow p).mul (pos_growth j)
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := cut_observable_deriv hν hg he S fG ht
  have bd (t : ℝ) : ‖-((∫ z,cutEnergy S g z.1*(z.1 i^p*z.1 j) ∂cutLaw S ν g ε t)-
      (∫ z : Ph,cutEnergy S g z.1 ∂cutLaw S ν g ε t)*(∫ z,z.1 i^p*z.1 j ∂cutLaw S ν g ε t))‖≤C := by
    rw [norm_neg,Real.norm_eq_abs]
    exact @cut_cov_bound n M _ (cutBonds S t) ν g ε hν hg he p hp hp4 S i j
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun t => ∫ z,z.1 i^p*z.1 j ∂cutLaw S ν g ε t)
    der (fun t _ => bd t) 1 ⟨zero_le_one,le_rfl⟩
  simpa [Real.norm_eq_abs] using this

end
end SlabHeat3D.Bonded
