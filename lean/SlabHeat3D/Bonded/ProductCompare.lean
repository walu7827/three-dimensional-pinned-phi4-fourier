import SlabHeat3D.Bonded.InverseCompare

/-! # M3, Lemma st-symbol: `N₃H` on the slab against the column

Paper (proof of Lemma st-symbol): "… multiplying by the slab inverse on
the left preserves the bound. The same holds for `N_3H` and its
derivative."

With `ι` the placement of the slab in a column of length `n`,
`(N₃H)_N-(N₃H)_n∘ι = (N₃^N-N₃^n∘ι)H_N + (N₃^n∘ι)(H_N-H_n∘ι) - ∑_{y∉slab}N₃^n(ιi,y)H_n(y,ιk)`:
the end difference of `N₃` (`slab_column_two_point`, `p=3`), the end
difference of the inverses (`slab_column_inverse`) and the convolution
crossing the ends.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "a" => slabDecayRate ν g
local notation "S" => stiffW ν g
local notation "G" => (slabGreenBound ν g+1)

/-- `N₃H`. -/
def n3Stiff (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  SlabHeat3D.gibbsN3 n M ν g ε*exactStiffness n M ν g ε

theorem n3_moment {n : ℕ} (x y : Site n M) :
    SlabHeat3D.gibbsN3 n M ν g ε x y=∫ u,u.1 x^3*u.1 y ∂SlabHeat3D.gibbs n M ν g ε := by
  simp [SlabHeat3D.gibbsN3,positionMoment,mul_comm]

include hν hg he in
theorem n3_entry {n : ℕ} (x y : Site n M) :
    |SlabHeat3D.gibbsN3 n M ν g ε x y|≤3/ν^2*G*Real.exp (-a*slabDistance x y) := by
  obtain ⟨h0,h1⟩ := gibbsN3_decay hν hg he x y
  rw [abs_of_nonneg h0]; linarith

theorem sum_le_geom {n : ℕ} (i : Site n M) {f : Site n M → ℝ} {s : Finset (Site n M)} {c t : ℝ}
    (ht : 0<t) (hc : 0≤c) (h : ∀ j ∈ s,|f j|≤c*Real.exp (-t*slabDistance i j)) :
    |∑ j ∈ s,f j|≤c*geomQ t := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum]; unfold geomQ
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => (Real.exp_pos _).le)).trans (slab_exponential_sum i ht)) hc

/-- The constant of the `N₃H` comparison. -/
def productConst (ν g : ℝ) : ℝ :=
  2*stiffW ν g*(2*cutConst ν g)*geomQ (slabDecayRate ν g/6)+
    3/ν^2*(slabGreenBound ν g+1)*inverseConst ν g*geomQ (slabDecayRate ν g/24)+
    3/ν^2*(slabGreenBound ν g+1)*(2*stiffW ν g)*geomQ (slabDecayRate ν g/6)

include hν hg he in
/-- **Lemma st-symbol: `N₃H` on the slab and on the column differ by an
end-bounded matrix**, `≤C e^{-a d(i,k)/24} e^{-a·depth(i)/6}`. -/
theorem slab_column_n3stiff {L N n : ℕ} (hLN : L+N≤n) (hsm : ε*n3W ν g≤1/2) (i k : Site N M) :
    |n3Stiff N M ν g ε i k-n3Stiff n M ν g ε (slabSite hLN i) (slabSite hLN k)|≤
      productConst ν g*Real.exp (-a*slabDistance i k/24)*Real.exp (-a*(depth i : ℝ)/6) := by
  set ι := slabSite (M:=M) hLN
  set N3N := SlabHeat3D.gibbsN3 N M ν g ε
  set N3n := SlabHeat3D.gibbsN3 n M ν g ε
  set HN := exactStiffness N M ν g ε
  set Hn := exactStiffness n M ν g ε
  have a0 := slab_decay_pos hν hg
  have S0 := stiffW_nonneg hν hg
  have C0 := cc_nonneg hν hg
  have G0 : 0≤G := by have := slab_green_bound_pos hν hg; linarith
  have I0 : 0 ≤ inverseConst ν g := by
    have := excessConst_nonneg hν hg; unfold inverseConst geomQ; positivity
  have N0 : 0≤3/ν^2*G := by positivity
  set Ψ := Real.exp (-a*slabDistance i k/24)*Real.exp (-a*(depth i : ℝ)/6)
  have Ψ0 : 0≤Ψ := by positivity
  have dp : (0 : ℝ)≤depth i := Nat.cast_nonneg _
  -- the decomposition
  have dec : n3Stiff N M ν g ε i k-n3Stiff n M ν g ε (ι i) (ι k)=
      (∑ j,(N3N i j-N3n (ι i) (ι j))*HN j k)+(∑ j,N3n (ι i) (ι j)*(HN j k-Hn (ι j) (ι k)))-
        ∑ y ∈ univ \ univ.image ι,N3n (ι i) y*Hn y (ι k) := by
    have h := (sum_sdiff (subset_univ (univ.image ι)) (f:=fun y => N3n (ι i) y*Hn y (ι k))).symm
    rw [sum_image (fun x _ y _ e => slabSite_injective hLN e)] at h
    unfold n3Stiff
    rw [Matrix.mul_apply,Matrix.mul_apply,h]
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [dec]
  have s1 : |∑ j,(N3N i j-N3n (ι i) (ι j))*HN j k|≤2*S*(2*cutConst ν g)*Ψ*geomQ (a/6) := by
    refine sum_le_geom i (by positivity) (by positivity) fun j _ => ?_
    have h1 := slab_column_two_point hν hg he (p:=3) (by decide) (by norm_num) hLN i j
    rw [← n3_moment,← n3_moment,abs_sub_comm] at h1
    have h2 := stiffness_entry hν hg he hsm j k
    have tri := slab_distance_triangle i j k
    have d1 := slab_distance_nonneg i j
    have d2 := slab_distance_nonneg j k
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-a*slabDistance i j/3)*Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6)*
        Real.exp (-a*slabDistance j k)≤Ψ*Real.exp (-(a/6)*slabDistance i j) := by
      simp only [Ψ,← Real.exp_add]
      have : (depth i : ℝ)=((min i.1.val (N-i.1.val) : ℕ) : ℝ) := rfl
      exact Real.exp_le_exp.2 (by nlinarith)
    calc 2*cutConst ν g*Real.exp (-a*slabDistance i j/3)*Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6)*
          (2*S*Real.exp (-a*slabDistance j k))
        = 2*S*(2*cutConst ν g)*(Real.exp (-a*slabDistance i j/3)*
          Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6)*Real.exp (-a*slabDistance j k)) := by ring
      _ ≤ 2*S*(2*cutConst ν g)*(Ψ*Real.exp (-(a/6)*slabDistance i j)) := by gcongr
      _ = _ := by ring
  have s2 : |∑ j,N3n (ι i) (ι j)*(HN j k-Hn (ι j) (ι k))|≤3/ν^2*G*inverseConst ν g*Ψ*geomQ (a/24) := by
    refine sum_le_geom i (by positivity) (by positivity) fun j _ => ?_
    have h1 := n3_entry hν hg he (ι i) (ι j)
    rw [slab_distance_embed] at h1
    have h2 := slab_column_inverse hν hg he hLN hsm j k
    have lip := depth_lip i j
    have tri := slab_distance_triangle i j k
    have d1 := slab_distance_nonneg i j
    have d2 := slab_distance_nonneg j k
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-a*slabDistance i j)*(Real.exp (-a*slabDistance j k/12)*
        Real.exp (-a*(depth j : ℝ)/6))≤Ψ*Real.exp (-(a/24)*slabDistance i j) := by
      simp only [Ψ,← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc 3/ν^2*G*Real.exp (-a*slabDistance i j)*(inverseConst ν g*Real.exp (-a*slabDistance j k/12)*
          Real.exp (-a*(depth j : ℝ)/6))
        = 3/ν^2*G*inverseConst ν g*(Real.exp (-a*slabDistance i j)*(Real.exp (-a*slabDistance j k/12)*
          Real.exp (-a*(depth j : ℝ)/6))) := by ring
      _ ≤ 3/ν^2*G*inverseConst ν g*(Ψ*Real.exp (-(a/24)*slabDistance i j)) := by gcongr
      _ = _ := by ring
  have s3 : |∑ y ∈ univ \ univ.image ι,N3n (ι i) y*Hn y (ι k)|≤3/ν^2*G*(2*S)*Ψ*geomQ (a/6) := by
    refine sum_le_geom (ι i) (by positivity) (by positivity) fun y hy => ?_
    have hy' : y ∉ Set.range ι := by rintro ⟨x,rfl⟩; simp at hy
    have h1 := n3_entry hν hg he (ι i) y
    have h2 := stiffness_entry hν hg he hsm y (ι k)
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
    calc 3/ν^2*G*Real.exp (-a*slabDistance (ι i) y)*(2*S*Real.exp (-a*slabDistance y (ι k)))
        = 3/ν^2*G*(2*S)*(Real.exp (-a*slabDistance (ι i) y)*Real.exp (-a*slabDistance y (ι k))) := by ring
      _ ≤ 3/ν^2*G*(2*S)*(Ψ*Real.exp (-(a/6)*slabDistance (ι i) y)) := by gcongr
      _ = _ := by ring
  have e : productConst ν g*Real.exp (-a*slabDistance i k/24)*Real.exp (-a*(depth i : ℝ)/6)=
      2*S*(2*cutConst ν g)*Ψ*geomQ (a/6)+3/ν^2*G*inverseConst ν g*Ψ*geomQ (a/24)+
        3/ν^2*G*(2*S)*Ψ*geomQ (a/6) := by
    unfold productConst; simp only [Ψ]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3)

end
end SlabHeat3D.Bonded
