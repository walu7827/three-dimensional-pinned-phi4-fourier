import SlabHeat3D.SymbolCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # M3, Lemma st-spec: Chebyshev divided differences

Paper (proof of Lemma st-spec): "For `x=-2cosθ` let `G_x(z)=(h(z)-h(x))/(z-x)`
… It is `1+O(ε)` on a fixed complex neighbourhood, so `G_x(P)^{-1}-I` and its
first `θ`-derivative are `O(ε)` and exponentially banded (uniform analyticity,
the propagation radius of Chebyshev polynomials and exponential tails)."

With `h(z)=a+z+εf(z)` and `f(-2cosα)=Σ_m c_m cos mα`, the divided difference
of each Chebyshev term is the trigonometric polynomial
`(cos mα-cos mθ)/(cosα-cosθ)=Σ_{j<m} w_j cos(jθ)S_{m-1-j}(α)`,
`S_n(α)=Σ_{i≤n}cos((n-2i)α)` (`w_0=1`, `w_j=2`), of degree `m-1` in `α`
(the propagation radius) with coefficients at most `2m` and `θ`-Lipschitz
with constant `2m²`. Summed against the exponentially decaying `c_m`
(exponential tails), the divided difference of `f` is the symbol of an
even, exponentially decaying, `θ`-Lipschitz kernel `divKernel c θ`.
-/

namespace SlabHeat3D
open Finset Real
noncomputable section

/-- `S_n(α)=Σ_{i≤n}cos((n-2i)α)`. -/
def chebS (n : ℕ) (α : ℝ) : ℝ := ∑ i ∈ range (n+1),cos (((n:ℝ)-2*i)*α)

theorem chebS_zero (α : ℝ) : chebS 0 α=1 := by simp [chebS]

theorem chebS_one (α : ℝ) : chebS 1 α=2*cos α := by
  simp [chebS,sum_range_succ]; ring_nf; rw [cos_neg]; ring

theorem chebS_rec (n : ℕ) (α : ℝ) : chebS (n+2) α=2*cos α*chebS (n+1) α-chebS n α := by
  have key (k : ℝ) : 2*cos α*cos (k*α)=cos ((k+1)*α)+cos ((k-1)*α) := by
    rw [show (k+1)*α=k*α+α by ring,show (k-1)*α=k*α-α by ring,cos_add,cos_sub]; ring
  unfold chebS
  rw [mul_sum]
  simp_rw [key]
  rw [sum_add_distrib]
  -- first sum: frequencies n+2-2i for i ≤ n+1
  have h1 : (∑ i ∈ range (n+1+1),cos ((((n+1:ℕ):ℝ)-2*i+1)*α))=
      (∑ i ∈ range (n+2+1),cos ((((n+2:ℕ):ℝ)-2*i)*α))-cos ((((n+2:ℕ):ℝ)-2*((n+2:ℕ):ℝ))*α) := by
    rw [sum_range_succ (f:=fun i : ℕ => cos ((((n+2:ℕ):ℝ)-2*i)*α)) (n+2),add_sub_cancel_right]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring_nf
  -- second sum: frequencies n-2i for i ≤ n+1
  have h2 : (∑ i ∈ range (n+1+1),cos ((((n+1:ℕ):ℝ)-2*i-1)*α))=
      (∑ i ∈ range (n+1),cos (((n:ℝ)-2*i)*α))+cos ((((n:ℝ)-2*((n+1:ℕ):ℝ)))*α) := by
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i _ => ?_; push_cast; ring_nf
    · push_cast; ring_nf
  rw [h1,h2]
  have e : cos ((((n+2:ℕ):ℝ)-2*((n+2:ℕ):ℝ))*α)=cos ((((n:ℝ)-2*((n+1:ℕ):ℝ)))*α) := by
    push_cast
    rw [show (((n:ℝ)+2)-2*((n:ℝ)+2))*α=-(((n:ℝ)+2)*α) by ring,
      show ((n:ℝ)-2*((n:ℝ)+1))*α=-(((n:ℝ)+2)*α) by ring]
  rw [e]; push_cast; ring

/-- The weights `w_0=1`, `w_j=2`. -/
def chebW (j : ℕ) : ℝ := if j=0 then 1 else 2

theorem chebW_le (j : ℕ) : |chebW j| ≤ 2 := by unfold chebW; split_ifs <;> norm_num

/-- `E_m(α,θ)=Σ_{j<m}w_j cos(jθ)S_{m-1-j}(α)`. -/
def chebE (m : ℕ) (α θ : ℝ) : ℝ := ∑ j ∈ range m,chebW j*cos (j*θ)*chebS (m-1-j) α

theorem chebE_rec (m : ℕ) (α θ : ℝ) :
    chebE (m+2) α θ=2*cos ((m+1)*θ)+2*cos α*chebE (m+1) α θ-chebE m α θ := by
  unfold chebE
  rw [sum_range_succ,sum_range_succ (n:=m),sum_range_succ (n:=m)]
  have hS (j : ℕ) (hj : j ∈ range m) : chebS (m+2-1-j) α=2*cos α*chebS (m+1-1-j) α-chebS (m-1-j) α := by
    have := mem_range.1 hj
    rw [show m+2-1-j=(m-1-j)+2 by omega,show m+1-1-j=(m-1-j)+1 by omega]
    exact chebS_rec _ _
  rw [sum_congr rfl fun j hj => by rw [hS j hj]]
  simp only [mul_sub,sum_sub_distrib]
  rw [show m+2-1-(m+1)=0 by omega,show m+2-1-m=1 by omega,show m+1-1-m=0 by omega,chebS_zero,chebS_one]
  have w1 : chebW (m+1)=2 := by simp [chebW]
  rw [w1]
  have e : (∑ j ∈ range m,chebW j*cos (j*θ)*(2*cos α*chebS (m+1-1-j) α))=
      2*cos α*∑ j ∈ range m,chebW j*cos (j*θ)*chebS (m+1-1-j) α := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  rw [e]; push_cast; ring

/-- **The divided difference of a Chebyshev term**:
`(cosα-cosθ)E_m(α,θ)=cos mα-cos mθ`. -/
theorem chebE_identity (m : ℕ) (α θ : ℝ) : (cos α-cos θ)*chebE m α θ=cos (m*α)-cos (m*θ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [chebE]
    | 1 => simp [chebE,chebW,chebS_zero]
    | k+2 =>
      rw [chebE_rec]
      have a := ih (k+1) (by omega)
      have b := ih k (by omega)
      have c (x : ℝ) : cos (((k+2:ℕ):ℝ)*x)=2*cos x*cos (((k+1:ℕ):ℝ)*x)-cos ((k:ℝ)*x) := by
        push_cast
        rw [show ((k:ℝ)+2)*x=((k:ℝ)+1)*x+x by ring,show (k:ℝ)*x=((k:ℝ)+1)*x-x by ring,cos_add,cos_sub]
        ring
      rw [c α,c θ]
      have e : (cos α-cos θ)*(2*cos ((k+1)*θ)+2*cos α*chebE (k+1) α θ-chebE k α θ)=
          2*cos ((k+1)*θ)*(cos α-cos θ)+2*cos α*((cos α-cos θ)*chebE (k+1) α θ)-
            (cos α-cos θ)*chebE k α θ := by ring
      rw [e,a,b]; push_cast; ring

/-! ### The kernel of `E_m` -/

/-- The cosine coefficients of `E_m(·,θ)`. -/
def chebK (m : ℕ) (θ : ℝ) (r : ℤ) : ℝ :=
  ∑ j ∈ range m,chebW j*cos (j*θ)*∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0

theorem chebK_hasSum (m : ℕ) (θ α : ℝ) :
    HasSum (fun r : ℤ => chebK m θ r*cos (r*α)) (chebE m α θ) := by
  have e : (fun r : ℤ => chebK m θ r*cos (r*α))=fun r => ∑ j ∈ range m,∑ i ∈ range (m-j),
      if r=(m:ℤ)-1-j-2*i then chebW j*cos (j*θ)*cos ((((m:ℤ)-1-j-2*i : ℤ) : ℝ)*α) else 0 := by
    funext r
    unfold chebK
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (m:ℤ)-1-j-2*i=r
    · subst h; simp
    · rw [if_neg h,if_neg (Ne.symm h)]; simp
  rw [e]
  have hs := hasSum_sum (s:=range m) fun j _ => hasSum_sum (s:=range (m-j)) fun i _ =>
    hasSum_ite_eq ((m:ℤ)-1-j-2*i) (chebW j*cos (j*θ)*cos ((((m:ℤ)-1-j-2*i : ℤ) : ℝ)*α))
  convert hs using 1
  unfold chebE chebS
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [mul_sum,show m-1-j+1=m-j by omega]
  refine sum_congr rfl fun i _ => ?_
  have c : (((m-1-j : ℕ) : ℝ)-2*i)=((((m:ℤ)-1-j-2*i : ℤ)) : ℝ) := by
    have : ((m-1-j : ℕ) : ℤ)=(m:ℤ)-1-j := by omega
    rw [show (((m-1-j : ℕ) : ℝ))=(((m-1-j : ℕ) : ℤ) : ℝ) by norm_cast,this]; push_cast; ring
  rw [c]

theorem chebK_summable (m : ℕ) (θ α : ℝ) : Summable (fun r : ℤ => chebK m θ r*cos (r*α)) :=
  (chebK_hasSum m θ α).summable

theorem symbol_chebK (m : ℕ) (θ α : ℝ) : symbolOf (chebK m θ) α=chebE m α θ :=
  (chebK_hasSum m θ α).tsum_eq

theorem ind_count (m j : ℕ) (r : ℤ) :
    0 ≤ (∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0) ∧
      (∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0) ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => by split_ifs <;> norm_num,?_⟩
  rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  have : (filter (fun i : ℕ => (m:ℤ)-1-j-2*i=r) (range (m-j))).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter] at ha hb
    omega
  exact_mod_cast this

theorem chebK_zero_of (m : ℕ) (θ : ℝ) {r : ℤ} (hr : (m:ℤ) ≤ |r|) : chebK m θ r=0 := by
  unfold chebK
  refine sum_eq_zero fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [sum_eq_zero fun i hi => ?_,mul_zero]
  have hi' := mem_range.1 hi
  rw [if_neg]
  intro e
  rcases abs_cases r with ⟨h1,_⟩|⟨h1,_⟩ <;> omega

theorem chebK_abs (m : ℕ) (θ : ℝ) (r : ℤ) : |chebK m θ r| ≤ 2*m := by
  unfold chebK
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ j ∈ range m,|chebW j*cos (j*θ)*∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0| ≤ 2 := by
    intro j _
    obtain ⟨a0,a1⟩ := ind_count m j r
    rw [abs_mul,abs_mul,abs_of_nonneg a0]
    have := chebW_le j
    have := abs_cos_le_one (j*θ)
    calc |chebW j| * |cos (j*θ)| * _ ≤ 2*1*1 := by gcongr
      _ = 2 := by ring
  refine (sum_le_sum b).trans ?_
  simp; linarith

theorem chebK_lip (m : ℕ) (θ θ' : ℝ) (r : ℤ) : |chebK m θ r-chebK m θ' r| ≤ 2*m^2*|θ-θ'| := by
  unfold chebK
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ j ∈ range m,|chebW j*cos (j*θ)*(∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0)-
      chebW j*cos (j*θ')*∑ i ∈ range (m-j),if (m:ℤ)-1-j-2*i=r then (1:ℝ) else 0| ≤ 2*m*|θ-θ'| := by
    intro j hj
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.1 hj).le
    obtain ⟨a0,a1⟩ := ind_count m j r
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg a0]
    have w := chebW_le j
    have c : |cos (j*θ)-cos (j*θ')| ≤ j*|θ-θ'| := by
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [← mul_sub,abs_mul,Nat.abs_cast]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
    calc |chebW j| * |cos (j*θ)-cos (j*θ')| * _ ≤ 2*(m*|θ-θ'|)*1 := by
          gcongr; exact c.trans (mul_le_mul_of_nonneg_right hj' (abs_nonneg _))
      _ = _ := by ring
  refine (sum_le_sum b).trans (le_of_eq ?_)
  simp; ring

theorem chebK_even (m : ℕ) (θ : ℝ) (r : ℤ) : chebK m θ (-r)=chebK m θ r := by
  unfold chebK
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have e : (((m-j-1-i : ℕ) : ℤ))=(m:ℤ)-j-1-i := by omega
  rw [e]
  have iff : ((m:ℤ)-1-j-2*((m:ℤ)-j-1-i)=-r) ↔ ((m:ℤ)-1-j-2*i=r) := by constructor <;> intro h <;> linarith
  exact if_congr iff rfl rfl

end
end SlabHeat3D
