import SlabHeat3D.Bonded.ColumnLimit
import SlabHeat3D.StSymbolInverse

/-! # M3, Lemma st-symbol: slab inverse against the restricted column inverse

Paper (proof of Lemma st-symbol): "The difference between the slab inverse
and the restricted column inverse is end-bounded: multiply the restricted
column inverse by the slab covariance; the excess over the identity
consists of the end difference just proved and of convolutions crossing
the ends and returning, and multiplying by the slab inverse on the left
preserves the bound."

Here the slab (`N`) sits at offset `L` in a column of length `n`, `R` is
the restriction of the column stiffness `H_n=Σ_n^{-1}` to the slab and
`E=RΣ_N-1`. Since `H_nΣ_n=1`,
`E_{ik}=∑_{j∈slab}(H_n)_{ιi,ιj}(Σ_N-Σ_n)_{jk}-∑_{j'∉slab}(H_n)_{ιi,j'}(Σ_n)_{j',ιk}`:
the end difference (`slab_column_two_point`) and the convolutions crossing
the ends. Then `R-H_N=EH_N`. All bounds use only the exponential banding
of `H` (`exact_stiffness_banded`) and `Σ` (`gibbs_cov_decay`), so they are
uniform in `n`, `N`, `L`, the period and `0≤ε` small.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

/-- The depth `min(l,N-l)` of a slab site below the nearer end. -/
def depth {N : ℕ} (i : Site N M) : ℕ := min i.1.val (N-i.1.val)

omit [NeZero M] in
theorem layer_le_dist {N : ℕ} (i j : Site N M) :
    (((i.1.val : ℤ)-j.1.val).natAbs : ℝ)≤slabDistance i j := by
  unfold slabDistance slabSteps
  push_cast
  have := Nat.cast_nonneg (α:=ℝ) ((j.2.1-i.2.1).valMinAbs.natAbs)
  have := Nat.cast_nonneg (α:=ℝ) ((j.2.2-i.2.2).valMinAbs.natAbs)
  simp only [Int.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast] at *
  rw [abs_sub_comm]; linarith

omit [NeZero M] in
/-- The depth is `1`-Lipschitz in the slab distance. -/
theorem depth_lip {N : ℕ} (i j : Site N M) : (depth i : ℝ)≤depth j+slabDistance i j := by
  have h := layer_le_dist i j
  have : depth i≤depth j+((i.1.val : ℤ)-j.1.val).natAbs := by
    unfold depth; have := i.1.isLt; have := j.1.isLt; omega
  calc (depth i : ℝ) ≤ ((depth j+((i.1.val : ℤ)-j.1.val).natAbs : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; linarith

omit [NeZero M] in
/-- A column site outside the slab is at least the depth away from every slab site. -/
theorem depth_le_outside {L N n : ℕ} (hLN : L+N≤n) (i : Site N M) (y : Site n M)
    (hy : y ∉ Set.range (slabSite hLN)) : (depth i : ℝ)≤slabDistance (slabSite hLN i) y := by
  have h := layer_le_dist (slabSite hLN i) y
  have out : y.1.val<L ∨ L+N<y.1.val := by
    by_contra c; push_neg at c
    exact hy ⟨(⟨y.1.val-L,by omega⟩,y.2),by
      simp only [slabSite,slabLayer]; ext <;> simp; omega⟩
  have : depth i≤((((slabSite hLN i).1.val : ℤ)-y.1.val).natAbs) := by
    simp only [slabSite,slabLayer,depth]; have := i.1.isLt; omega
  calc (depth i : ℝ) ≤ ((((slabSite hLN i).1.val : ℤ)-y.1.val).natAbs : ℕ) := by exact_mod_cast this
    _ ≤ _ := h

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "a" => slabDecayRate ν g
local notation "S" => stiffW ν g
local notation "G" => (slabGreenBound ν g+1)

include hν hg he in
theorem stiffness_entry {n : ℕ} (hsm : ε*n3W ν g≤1/2) (x y : Site n M) :
    |exactStiffness n M ν g ε x y|≤2*S*Real.exp (-a*slabDistance x y) := by
  have b := (exact_stiffness_banded hν hg he hsm x).1
  have t : |exactStiffness n M ν g ε x y| * Real.exp (a*slabDistance x y)≤2*S :=
    (single_le_sum (f:=fun j => |exactStiffness n M ν g ε x j| * Real.exp (a*slabDistance x j))
      (fun j _ => by positivity) (mem_univ y)).trans b
  have e : Real.exp (-a*slabDistance x y)*Real.exp (a*slabDistance x y)=1 := by
    rw [← Real.exp_add]; simp
  calc _ = |exactStiffness n M ν g ε x y| * Real.exp (a*slabDistance x y)*Real.exp (-a*slabDistance x y) := by
        rw [mul_assoc,mul_comm (Real.exp (a*_)),e,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right t (Real.exp_pos _).le

include hν hg he in
theorem cov_entry {n : ℕ} (x y : Site n M) :
    |SlabHeat3D.gibbsCov n M ν g ε x y|≤G*Real.exp (-a*slabDistance x y) := by
  obtain ⟨h0,h1⟩ := gibbs_cov_decay hν hg he x y
  rwa [abs_of_nonneg h0]

theorem cov_moment {n : ℕ} (x y : Site n M) :
    SlabHeat3D.gibbsCov n M ν g ε x y=∫ u,u.1 x^1*u.1 y ∂SlabHeat3D.gibbs n M ν g ε := by
  simp [SlabHeat3D.gibbsCov,positionMoment]

/-- `Σ_j e^{-t d(i,j)}` over the column, with the slab rate notation. -/
def geomQ (t : ℝ) : ℝ := (2*(1+1/t))^3

/-- The excess `E=RΣ_N-1`. -/
def excess {L N n : ℕ} (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g ε : ℝ) :
    Matrix (Site N M) (Site N M) ℝ :=
  Matrix.of (fun i k => exactStiffness n M ν g ε (slabSite hLN i) (slabSite hLN k))*
    SlabHeat3D.gibbsCov N M ν g ε-1

include hν hg he in
/-- **The excess over the identity**: the end difference and the
convolutions crossing the ends. -/
theorem excess_eq {L N n : ℕ} (hLN : L+N≤n) (i k : Site N M) :
    excess hLN M ν g ε i k=
      (∑ j,exactStiffness n M ν g ε (slabSite hLN i) (slabSite hLN j)*
        (SlabHeat3D.gibbsCov N M ν g ε j k-SlabHeat3D.gibbsCov n M ν g ε (slabSite hLN j) (slabSite hLN k)))-
      ∑ y ∈ univ \ univ.image (slabSite hLN),
        exactStiffness n M ν g ε (slabSite hLN i) y*SlabHeat3D.gibbsCov n M ν g ε y (slabSite hLN k) := by
  set ι := slabSite (M:=M) hLN
  have u := gibbs_cov_unit (n:=n) (M:=M) hν hg he
  have one : exactStiffness n M ν g ε*SlabHeat3D.gibbsCov n M ν g ε=1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have d := congrFun (congrFun one (ι i)) (ι k)
  rw [Matrix.mul_apply,← sum_sdiff (subset_univ (univ.image ι)),
    sum_image (fun x _ y _ h => slabSite_injective hLN h)] at d
  have hδ : (1 : Matrix (Site n M) (Site n M) ℝ) (ι i) (ι k)=(1 : Matrix (Site N M) (Site N M) ℝ) i k := by
    simp only [Matrix.one_apply]; exact if_congr (slabSite_injective hLN).eq_iff rfl rfl
  rw [hδ] at d
  unfold excess
  rw [Matrix.sub_apply,Matrix.mul_apply,← d]
  simp only [Matrix.of_apply]
  simp only [mul_sub,sum_sub_distrib]
  ring

/-- The constants of the excess and of the inverse difference. -/
def excessConst (ν g : ℝ) : ℝ :=
  2*stiffW ν g*geomQ (slabDecayRate ν g/6)*(2*cutConst ν g+(slabGreenBound ν g+1))
def inverseConst (ν g : ℝ) : ℝ := 2*stiffW ν g*excessConst ν g*geomQ (slabDecayRate ν g/12)

include hν hg in
theorem stiffW_nonneg : 0≤S := by
  have := (slab_decay_pos hν hg).le
  unfold stiffW; positivity

include hν hg in
theorem excessConst_nonneg : 0≤excessConst ν g := by
  have a0 := slab_decay_pos hν hg
  have := cc_nonneg hν hg
  have := slab_green_bound_pos hν hg
  have := stiffW_nonneg hν hg
  unfold excessConst geomQ; positivity

include hν hg he in
/-- **The excess is end-bounded**: `|E_{ik}|≤C e^{-a(d(i,k)+depth i)/6}`. -/
theorem excess_bound {L N n : ℕ} (hLN : L+N≤n) (hsm : ε*n3W ν g≤1/2) (i k : Site N M) :
    |excess hLN M ν g ε i k|≤excessConst ν g*Real.exp (-a*(slabDistance i k+depth i)/6) := by
  set ι := slabSite (M:=M) hLN
  have a0 := slab_decay_pos hν hg
  have S0 := stiffW_nonneg hν hg
  have C0 := cc_nonneg hν hg
  have G0 : 0≤G := by have := slab_green_bound_pos hν hg; linarith
  set Ψ := Real.exp (-a*(slabDistance i k+depth i)/6)
  have Q := fun (x : Site n M) => slab_exponential_sum x (t:=a/6) (by positivity)
  have QN := fun (x : Site N M) => slab_exponential_sum x (t:=a/6) (by positivity)
  -- the end difference
  have t1 (j : Site N M) : |exactStiffness n M ν g ε (ι i) (ι j)*
      (SlabHeat3D.gibbsCov N M ν g ε j k-SlabHeat3D.gibbsCov n M ν g ε (ι j) (ι k))|≤
      2*S*(2*cutConst ν g)*Ψ*Real.exp (-(a/6)*slabDistance i j) := by
    have h1 := stiffness_entry hν hg he hsm (ι i) (ι j)
    have h2 := slab_column_two_point hν hg he (p:=1) odd_one (by norm_num) hLN j k
    rw [← cov_moment,← cov_moment,abs_sub_comm] at h2
    rw [slab_distance_embed] at h1
    have lip := depth_lip i j
    have tri := slab_distance_triangle i j k
    have dj := slab_distance_nonneg i j
    have dk := slab_distance_nonneg j k
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-a*slabDistance i j)*(Real.exp (-a*slabDistance j k/3)*
        Real.exp (-a*((min j.1.val (N-j.1.val) : ℕ) : ℝ)/6))≤Ψ*Real.exp (-(a/6)*slabDistance i j) := by
      simp only [Ψ,← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      change _ ≤ _+-(a/6)*slabDistance i j
      have : (depth j : ℝ)=((min j.1.val (N-j.1.val) : ℕ) : ℝ) := rfl
      nlinarith
    calc 2*S*Real.exp (-a*slabDistance i j)*(2*cutConst ν g*Real.exp (-a*slabDistance j k/3)*
          Real.exp (-a*((min j.1.val (N-j.1.val) : ℕ) : ℝ)/6))
        = 2*S*(2*cutConst ν g)*(Real.exp (-a*slabDistance i j)*(Real.exp (-a*slabDistance j k/3)*
          Real.exp (-a*((min j.1.val (N-j.1.val) : ℕ) : ℝ)/6))) := by ring
      _ ≤ 2*S*(2*cutConst ν g)*(Ψ*Real.exp (-(a/6)*slabDistance i j)) := by gcongr
      _ = _ := by ring
  -- the crossing convolutions
  have t2 (y : Site n M) (hy : y ∈ univ \ univ.image ι) :
      |exactStiffness n M ν g ε (ι i) y*SlabHeat3D.gibbsCov n M ν g ε y (ι k)|≤
        2*S*G*Ψ*Real.exp (-(a/6)*slabDistance (ι i) y) := by
    have hy' : y ∉ Set.range ι := by
      rintro ⟨x,rfl⟩; simp at hy
    have h1 := stiffness_entry hν hg he hsm (ι i) y
    have h2 := cov_entry hν hg he y (ι k)
    have out := depth_le_outside hLN i y hy'
    have tri := slab_distance_triangle (ι i) y (ι k)
    rw [slab_distance_embed] at tri
    have d1 := slab_distance_nonneg (ι i) y
    have d2 := slab_distance_nonneg y (ι k)
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-a*slabDistance (ι i) y)*Real.exp (-a*slabDistance y (ι k))≤
        Ψ*Real.exp (-(a/6)*slabDistance (ι i) y) := by
      simp only [Ψ,← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc 2*S*Real.exp (-a*slabDistance (ι i) y)*(G*Real.exp (-a*slabDistance y (ι k)))
        = 2*S*G*(Real.exp (-a*slabDistance (ι i) y)*Real.exp (-a*slabDistance y (ι k))) := by ring
      _ ≤ 2*S*G*(Ψ*Real.exp (-(a/6)*slabDistance (ι i) y)) := by gcongr
      _ = _ := by ring
  rw [excess_eq hν hg he hLN i k]
  have s1 : |∑ j,exactStiffness n M ν g ε (ι i) (ι j)*
      (SlabHeat3D.gibbsCov N M ν g ε j k-SlabHeat3D.gibbsCov n M ν g ε (ι j) (ι k))|≤
      2*S*(2*cutConst ν g)*Ψ*geomQ (a/6) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => t1 j).trans ?_)
    rw [← mul_sum]; unfold geomQ
    exact mul_le_mul_of_nonneg_left (QN i) (by positivity)
  have s2 : |∑ y ∈ univ \ univ.image ι,exactStiffness n M ν g ε (ι i) y*
      SlabHeat3D.gibbsCov n M ν g ε y (ι k)|≤2*S*G*Ψ*geomQ (a/6) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy => t2 y hy).trans ?_)
    rw [← mul_sum]; unfold geomQ
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (Real.exp_pos _).le)).trans (Q (ι i))) (by positivity)
  have e : excessConst ν g*Ψ=2*S*(2*cutConst ν g)*Ψ*geomQ (a/6)+2*S*G*Ψ*geomQ (a/6) := by
    unfold excessConst; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add s1 s2)

include hν hg he in
/-- **Lemma st-symbol: the slab inverse and the restricted column inverse
differ by an end-bounded matrix**,
`|(H_N)_{ik}-(H_n)_{ιi,ιk}|≤C e^{-a d(i,k)/12} e^{-a·depth(i)/6}`,
uniformly in the column, the slab, its position, the period and small `ε`. -/
theorem slab_column_inverse {L N n : ℕ} (hLN : L+N≤n) (hsm : ε*n3W ν g≤1/2) (i k : Site N M) :
    |exactStiffness N M ν g ε i k-exactStiffness n M ν g ε (slabSite hLN i) (slabSite hLN k)|≤
      inverseConst ν g*Real.exp (-a*slabDistance i k/12)*Real.exp (-a*(depth i : ℝ)/6) := by
  set R : Matrix (Site N M) (Site N M) ℝ :=
    Matrix.of fun i k => exactStiffness n M ν g ε (slabSite hLN i) (slabSite hLN k)
  set HN := exactStiffness N M ν g ε
  have a0 := slab_decay_pos hν hg
  have S0 := stiffW_nonneg hν hg
  have E0 := excessConst_nonneg hν hg
  have u := gibbs_cov_unit (n:=N) (M:=M) hν hg he
  have one : SlabHeat3D.gibbsCov N M ν g ε*HN=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have key : R-HN=excess hLN M ν g ε*HN := by
    unfold excess
    rw [Matrix.sub_mul,Matrix.mul_assoc,one,Matrix.mul_one,Matrix.one_mul]
  have ent := congrFun (congrFun key i) k
  rw [Matrix.sub_apply,Matrix.mul_apply] at ent
  rw [abs_sub_comm]
  change |R i k-HN i k|≤_
  rw [ent]
  have t (j : Site N M) : |excess hLN M ν g ε i j*HN j k|≤
      2*S*excessConst ν g*(Real.exp (-a*slabDistance i k/12)*Real.exp (-a*(depth i : ℝ)/6))*
        Real.exp (-(a/12)*slabDistance i j) := by
    have h1 := excess_bound hν hg he hLN hsm i j
    have h2 := stiffness_entry hν hg he hsm j k
    have tri := slab_distance_triangle i j k
    have d1 := slab_distance_nonneg i j
    have d2 := slab_distance_nonneg j k
    have dp : (0 : ℝ)≤depth i := Nat.cast_nonneg _
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-a*(slabDistance i j+depth i)/6)*Real.exp (-a*slabDistance j k)≤
        Real.exp (-a*slabDistance i k/12)*Real.exp (-a*(depth i : ℝ)/6)*
          Real.exp (-(a/12)*slabDistance i j) := by
      simp only [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc excessConst ν g*Real.exp (-a*(slabDistance i j+depth i)/6)*(2*S*Real.exp (-a*slabDistance j k))
        = 2*S*excessConst ν g*(Real.exp (-a*(slabDistance i j+depth i)/6)*Real.exp (-a*slabDistance j k)) := by ring
      _ ≤ _ := by rw [mul_assoc (2*S*excessConst ν g)]; gcongr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => t j).trans ?_)
  rw [← mul_sum]
  have Q := slab_exponential_sum i (t:=a/12) (by positivity)
  calc _ ≤ 2*S*excessConst ν g*(Real.exp (-a*slabDistance i k/12)*Real.exp (-a*(depth i : ℝ)/6))*
        geomQ (a/12) := mul_le_mul_of_nonneg_left Q (by positivity)
    _ = _ := by unfold inverseConst; ring

end
end SlabHeat3D.Bonded
