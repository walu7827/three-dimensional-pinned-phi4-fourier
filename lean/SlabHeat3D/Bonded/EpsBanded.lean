import SlabHeat3D.Bonded.EndCalculus

/-! # M3, Lemma st-symbol: `Σ`, `N₃`, `H` are Lipschitz in `ε`, banded

Paper (proof of Lemma st-symbol): "Both `Σ` and `N_3`, and their first
derivatives in the quartic coefficient, are exponentially banded …"

The Ward identities give the `ε`-dependence in closed form:
`KΣ+εN₃=1` gives `Σ_ε-Σ_0=-εK^{-1}N₃` (`Σ_0=K^{-1}`); the next Ward
identity `N₃K=3D-εT` (`D=diag μ[q_i²]`, `T_{ij}=μ[q_i³q_j³]`) gives
`N₃=(3D-εT)K^{-1}`, so `N₃(ε)-N₃(0)=3(D_ε-D_0)K^{-1}-εTK^{-1}` with
`D_ε-D_0=-ε diag(K^{-1}N₃)`; and `H_ε-H_0=εN₃H`. The only new input is
the decay of `μ[q_i³q_j³]`, an odd two-group moment
(`static_two_group_estimate`). Hence `Σ`, `N₃`, `H` change by `ε` times
an exponentially banded matrix, uniformly in the column and the period.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Odd
variable {n M : ℕ} [NeZero M] [BondWeights n]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
/-- **Odd two-point moments decay**: `|μ[q_i^p q_j^r]|≤Ce^{-a d(i,j)}`. -/
theorem odd_pair_static {p r : ℕ} (hp : Odd p) (hr : Odd r) (hp4 : p≤4) (hr4 : r≤4) (i j : Site n M) :
    |∫ x,x.1 i^p*x.1 j^r ∂staticLaw ν g ε (0 : Field n M) 1|≤splitConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j) := by
  set s : Fin 2 → Site n M := ![i,j]
  set F : Fin 2 → Phase n M → ℝ := fun k x => x.1 (s k)^(![p,r] k)
  have hF (k : Fin 2) : SiteTest (s k) 4 (F k) :=
    site_power_test (s k) _ (by fin_cases k <;> simp [hp4,hr4])
  have b := static_two_group_estimate hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ (by norm_num : (0:ℝ)≤4) s
    F hF (r:=4) (static_gradient_covariance hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩) slabDistance
    slab_distance_self (slab_decay_pos hν hg).le (slab_green_bound_pos hν hg).le
    (slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=0) (fun _ => le_rfl))
    {0} {1} (by simp) (by simp) (by simp) (slabDistance i j)
    (by intro x hx y hy; simp only [mem_singleton] at hx hy; subst hx hy; exact le_rfl)
  have z (k : Fin 2) (hk : Odd (![p,r] k)) : labelMoment (staticLaw ν g ε (0 : Field n M) 1) F {k}=0 := by
    simp only [labelMoment,prod_singleton,F]
    have e := static_neg hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ (fun x => x.1 (s k)^(![p,r] k))
    change (∫ x : Phase n M,(-x.1 (s k))^(![p,r] k) ∂staticLaw ν g ε (0 : Field n M) 1)=_ at e
    simp only [hk.neg_pow,integral_neg] at e
    linarith
  rw [z 0 (by simpa using hp),zero_mul,sub_zero] at b
  have e : labelMoment (staticLaw ν g ε (0 : Field n M) 1) F ({0} ∪ {1})=
      ∫ x,x.1 i^p*x.1 j^r ∂staticLaw ν g ε (0 : Field n M) 1 := by
    simp only [labelMoment,F,s]
    congr 1; funext x
    rw [show ({0} ∪ {1} : Finset (Fin 2))=univ by decide,Fin.prod_univ_two]; simp
  rw [e] at b
  refine b.trans ?_
  have hB : 0≤siteMomentCost ν 4 4 := site_cost_nonneg ν (by norm_num) 4
  have m : siteMomentCost ν 4 4^(({0} : Finset (Fin 2)).card+({1} : Finset (Fin 2)).card)≤
      max 1 (siteMomentCost ν 4 4)^4 := by
    simp only [card_singleton]
    exact (pow_le_pow_left₀ hB (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) (by norm_num))
  have := slab_green_bound_pos hν hg
  unfold splitConst
  have e0 : 0≤(slabGreenBound ν g+1)*((4:ℕ):ℝ)^2*Real.exp (-slabDecayRate ν g*slabDistance i j) := by positivity
  calc _ ≤ (slabGreenBound ν g+1)*((4:ℕ):ℝ)^2*Real.exp (-slabDecayRate ν g*slabDistance i j)*
        max 1 (siteMomentCost ν 4 4)^4 := mul_le_mul_of_nonneg_left m e0
    _ = _ := by push_cast; ring
end Odd

variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "a" => slabDecayRate ν g
local notation "K" => SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M)

include hν hg he in
theorem gibbs_odd_pair {p r : ℕ} (hp : Odd p) (hr : Odd r) (hp4 : p≤4) (hr4 : r≤4) (i j : Site n M) :
    |∫ x,x.1 i^p*x.1 j^r ∂SlabHeat3D.gibbs n M ν g ε|≤splitConst ν g*Real.exp (-a*slabDistance i j) := by
  rw [← cut_one_law (∅ : Finset (Fin n))]
  letI := cutBonds (n:=n) (∅ : Finset (Fin n)) 1
  exact odd_pair_static hν hg he hp hr hp4 hr4 i j

/-- `T_{ij}=μ[q_i³q_j³]`. -/
def cubeCov (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  Matrix.of fun i j => ∫ x,x.1 i^3*x.1 j^3 ∂SlabHeat3D.gibbs n M ν g ε

/-- `D=diag μ[q_i²]`. -/
def varDiag (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  Matrix.diagonal fun i => SlabHeat3D.gibbsCov n M ν g ε i i

theorem hartree_symm (i j : Site n M) : K i j=K j i := by
  rw [← Matrix.transpose_apply K j i,hartree_transpose]

include hν hg he in
/-- **The second Ward identity**: `N₃K=3D-εT`. -/
theorem n3_ward : SlabHeat3D.gibbsN3 n M ν g ε*K=(3:ℝ) • varDiag n M ν g ε-ε • cubeCov n M ν g ε := by
  ext i j
  have w := position_power_ward hν hg he i j 3
  simp only [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,varDiag,cubeCov,
    Matrix.diagonal_apply,Matrix.of_apply]
  have h1 : (K *ᵥ fun b => positionMoment ν g ε i b 3 1) j=∑ b,SlabHeat3D.gibbsN3 n M ν g ε i b*K b j := by
    simp only [Matrix.mulVec,dotProduct]
    refine sum_congr rfl fun b _ => ?_
    rw [n3_moment,hartree_symm]; simp [positionMoment,mul_comm]
  have h2 : positionMoment ν g ε i j 3 3=∫ x,x.1 i^3*x.1 j^3 ∂SlabHeat3D.gibbs n M ν g ε := rfl
  have h3 : (∫ x : Phase n M,x.1 i^(3-1) ∂SlabHeat3D.gibbs n M ν g ε)=SlabHeat3D.gibbsCov n M ν g ε i i := by
    rw [cov_moment]; congr 1
  rw [h1,h2,h3] at w
  by_cases hij : i=j
  · subst hij; simp only [if_true,Pi.single_eq_same] at w ⊢; push_cast at w; linarith
  · rw [if_neg hij]; simp only [Pi.single_eq_of_ne (Ne.symm hij)] at w; linarith

include hν hg in
/-- `K^{-1}` is `Σ` at `ε=0`. -/
theorem cov_zero : SlabHeat3D.gibbsCov n M ν g 0=K⁻¹ := by
  have w := gibbs_ward_matrix (n:=n) (M:=M) hν hg (le_refl (0:ℝ))
  rw [zero_smul,add_zero] at w
  exact (Matrix.inv_eq_right_inv w).symm

include hν hg he in
theorem cov_eps : SlabHeat3D.gibbsCov n M ν g ε-SlabHeat3D.gibbsCov n M ν g 0=
    -(ε • (K⁻¹*SlabHeat3D.gibbsN3 n M ν g ε)) := by
  have w := gibbs_ward_matrix (n:=n) (M:=M) hν hg he
  have hK : IsUnit (SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M)).det := by
    have := congrArg Matrix.det (gibbs_ward_matrix (n:=n) (M:=M) hν hg (le_refl (0:ℝ)))
    rw [zero_smul,add_zero,Matrix.det_mul,Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  rw [cov_zero hν hg]
  have : SlabHeat3D.gibbsCov n M ν g ε=K⁻¹*(1-ε • SlabHeat3D.gibbsN3 n M ν g ε) := by
    rw [← w,add_sub_cancel_right,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hK,Matrix.one_mul]
  rw [this,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]; abel

include hν hg he in
theorem n3_formula : SlabHeat3D.gibbsN3 n M ν g ε=((3:ℝ) • varDiag n M ν g ε-ε • cubeCov n M ν g ε)*K⁻¹ := by
  have hK : IsUnit (SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M)).det := by
    have := congrArg Matrix.det (gibbs_ward_matrix (n:=n) (M:=M) hν hg (le_refl (0:ℝ)))
    rw [zero_smul,add_zero,Matrix.det_mul,Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  rw [← n3_ward hν hg he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hK,Matrix.mul_one]

include hν hg in
/-- The rate and constants of the banded Lipschitz bounds. -/
theorem banded_cov (ε' : ℝ) (he' : 0≤ε') :
    Banded (SlabHeat3D.gibbsCov n M ν g ε') (slabGreenBound ν g+1) a :=
  fun i k => cov_entry hν hg he' i k

include hν hg in
theorem banded_n3 (ε' : ℝ) (he' : 0≤ε') :
    Banded (SlabHeat3D.gibbsN3 n M ν g ε') (3/ν^2*(slabGreenBound ν g+1)) a :=
  fun i k => n3_entry hν hg he' i k

include hν hg in
theorem banded_Kinv : Banded K⁻¹ (slabGreenBound ν g+1) a := by
  rw [← cov_zero hν hg]; exact banded_cov hν hg 0 le_rfl

include hν hg in
theorem banded_cube (ε' : ℝ) (he' : 0≤ε') : Banded (cubeCov n M ν g ε') (splitConst ν g) a :=
  fun i k => gibbs_odd_pair hν hg he' (by decide) (by decide) (by norm_num) (by norm_num) i k

include hν hg in
theorem banded_stiff (ε' : ℝ) (he' : 0≤ε') (hsm : ε'*n3W ν g≤1/2) :
    Banded (exactStiffness n M ν g ε') (2*stiffW ν g) a :=
  fun i k => stiffness_entry hν hg he' hsm i k

omit [NeZero M] in
theorem banded_diagonal [NeZero M] {f : Site n M → ℝ} {c r : ℝ} (hc : 0≤c) (hf : ∀ i,|f i|≤c) :
    Banded (Matrix.diagonal f) c r := by
  intro i k
  by_cases h : i=k
  · subst h; simp [Matrix.diagonal_apply_eq,slab_distance_self,hf]
  · rw [Matrix.diagonal_apply_ne _ h,abs_zero]; positivity

include hν hg in
theorem stiff_zero : exactStiffness n M ν g 0=K := by
  have w := exact_stiffness_ward (n:=n) (M:=M) hν hg (le_refl (0:ℝ))
  rwa [zero_smul,add_zero] at w

/-- The constant of the `ε`-Lipschitz bounds. -/
def epsConst (ν g : ℝ) : ℝ :=
  let G := slabGreenBound ν g+1
  let Nc := 3/ν^2*G
  let Q2 := geomQ (slabDecayRate ν g/2)
  G*Nc*Q2+(3*(G*Nc*Q2*G*Q2)+splitConst ν g*G*Q2)+Nc*(2*stiffW ν g)*Q2

include hν hg in
theorem epsConst_nonneg : 0≤epsConst ν g := by
  have := slab_green_bound_pos hν hg
  have := splitConst_nonneg hν hg
  have := stiffW_nonneg hν hg
  have := slab_decay_pos hν hg
  unfold epsConst geomQ; positivity

include hν hg he in
/-- **`Σ`, `N₃`, `H` are `ε`-Lipschitz, exponentially banded**, with
constant and rate depending only on `ν,g` (uniform in the column). -/
theorem eps_banded (hsm : ε*n3W ν g≤1/2) :
      Banded (SlabHeat3D.gibbsCov n M ν g ε-SlabHeat3D.gibbsCov n M ν g 0) (ε*epsConst ν g) (slabDecayRate ν g/2) ∧
      Banded (SlabHeat3D.gibbsN3 n M ν g ε-SlabHeat3D.gibbsN3 n M ν g 0) (ε*epsConst ν g) (slabDecayRate ν g/2) ∧
      Banded (exactStiffness n M ν g ε-exactStiffness n M ν g 0) (ε*epsConst ν g) (slabDecayRate ν g/2) := by
  have a0 := slab_decay_pos hν hg
  have G0 : 0≤slabGreenBound ν g+1 := by have := slab_green_bound_pos hν hg; linarith
  have T0 := splitConst_nonneg hν hg
  have S0 := stiffW_nonneg hν hg
  set G := slabGreenBound ν g+1
  set Nc := 3/ν^2*G
  have N0 : 0≤Nc := by positivity
  set Q2 := geomQ (a/2)
  have Q0 : 0≤Q2 := by unfold Q2 geomQ; positivity
  set cS := G*Nc*Q2
  have cS0 : 0≤cS := by positivity
  set cN := 3*(cS*G*Q2)+splitConst ν g*G*Q2
  have cN0 : 0≤cN := by positivity
  set cH := Nc*(2*stiffW ν g)*Q2
  have cH0 : 0≤cH := by positivity
  have eC : epsConst ν g=cS+cN+cH := rfl
  rw [eC]
  have hS : Banded (SlabHeat3D.gibbsCov n M ν g ε-SlabHeat3D.gibbsCov n M ν g 0) (ε*cS) (a/2) := by
    rw [cov_eps hν hg he,← neg_smul]
    have := ((banded_Kinv (n:=n) (M:=M) hν hg).mul (banded_n3 hν hg ε he) a0 G0 N0).smul (-ε)
    rwa [abs_neg,abs_of_nonneg he] at this
  refine ⟨hS.mono (by nlinarith) le_rfl,?_,?_⟩
  · have hD : Banded (varDiag n M ν g ε-varDiag n M ν g 0) (ε*cS) a := by
      unfold varDiag; rw [Matrix.diagonal_sub]
      refine banded_diagonal (by positivity) fun i => ?_
      have := hS i i
      rwa [slab_distance_self,mul_zero,Real.exp_zero,mul_one,Matrix.sub_apply] at this
    have e : SlabHeat3D.gibbsN3 n M ν g ε-SlabHeat3D.gibbsN3 n M ν g 0=
        (3:ℝ) • ((varDiag n M ν g ε-varDiag n M ν g 0)*K⁻¹)+(-ε) • (cubeCov n M ν g ε*K⁻¹) := by
      rw [n3_formula hν hg he,n3_formula hν hg le_rfl]
      simp only [zero_smul,sub_zero,Matrix.sub_mul,Matrix.smul_mul,neg_smul,smul_sub]; abel
    rw [e]
    have b1 := (hD.mul (banded_Kinv hν hg) a0 (by positivity) G0).smul (3:ℝ)
    have b2 := ((banded_cube (n:=n) (M:=M) hν hg ε he).mul (banded_Kinv hν hg) a0 T0 G0).smul (-ε)
    rw [abs_neg,abs_of_nonneg he] at b2
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at b1
    refine (b1.add b2).mono ?_ le_rfl
    have : 3*(ε*cS*G*Q2)+ε*(splitConst ν g*G*Q2)=ε*cN := by simp only [cN]; ring
    rw [this]; nlinarith
  · have w := exact_stiffness_ward (n:=n) (M:=M) hν hg he
    rw [stiff_zero hν hg]
    have e : exactStiffness n M ν g ε-K=ε • (SlabHeat3D.gibbsN3 n M ν g ε*exactStiffness n M ν g ε) := by
      conv_lhs => rw [w]
      abel
    rw [e]
    have b := ((banded_n3 (n:=n) (M:=M) hν hg ε he).mul (banded_stiff hν hg ε he hsm) a0 N0
      (by positivity)).smul ε
    rw [abs_of_nonneg he] at b
    exact b.mono (by nlinarith) le_rfl

end
end SlabHeat3D.Bonded
