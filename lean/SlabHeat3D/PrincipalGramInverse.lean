import SlabHeat3D.SymmetricDegreeGram
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

/-- In R21 the same highest-degree condition controls every principal
block. The constant can be enlarged in the later estimates. -/
theorem principal_gram_small {b : ℕ} {C : ℝ} (hb : L≤b)
    (hc : max 0 (degreeExponent ν g)≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) (hn : 0≤ε) :
    ε*R≤1/2 := by
  have pos : 0≤C := (le_max_left _ _).trans hc
  have ha : chartExponent ν g (variationExponent ν g)≤C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have ht : ((L:ℝ)+1)^2≤((b:ℝ)+1)^4 := by
    calc
      _ ≤ ((b:ℝ)+1)^2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by simp) (by decide)
  have e := Real.exp_le_exp.mpr (mul_le_mul ha ht (sq_nonneg _) pos)
  exact (mul_le_mul_of_nonneg_left e hn).trans (small.trans (by norm_num))

def actualDegreeGram : symmetricDegrees J L →ₗ[ℂ] symmetricDegrees J L :=
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  symmetricGramMap U γ

local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs

theorem actual_gram_lower (small : ε*R≤1/2) (y : symmetricDegrees J L) :
    (∑ a,‖y.val a‖^2)≤4*∑ a,‖(G y).val a‖^2 := by
  have pert := array_bound_complex (degree_gram_difference (L:=L) hν hg he hs) y.val
  have sub (a : T) :
      (∑ d,((degreeGram U γ a d-degreeGram U ρ a d:ℝ):ℂ)*y.val d)=
        (G y).val a-y.val a := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,
      harmonic_degree_identity hν hg he hs y.val y.property]
    rfl
  simp_rw [sub] at pert
  have e : (∑ a,‖y.val a‖^2)≤
      2*(∑ a,‖(G y).val a-y.val a‖^2)+2*∑ a,‖(G y).val a‖^2 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro a _
    generalize (G y).val a=x
    generalize y.val a=z
    have t : ‖z‖≤‖x‖+‖x-z‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x-z)
    nlinarith [sq_le_sq' (by linarith [norm_nonneg z] : -(‖x‖+‖x-z‖)≤‖z‖) t,
      sq_nonneg (‖x‖-‖x-z‖)]
  have q : (ε*R)^2≤(1/2:ℝ)^2 := by
    exact pow_le_pow_left₀ (mul_nonneg he (Real.exp_pos _).le) small 2
  linarith [mul_le_mul_of_nonneg_right q (sum_nonneg
    (s:=univ) (fun a _ => sq_nonneg ‖y.val a‖))]

/-- One inverse on the whole low-degree space, in the paper's squared
Euclidean norm on complex symmetric tensors. -/
theorem actual_gram_inverse (small : ε*R≤1/2) :
    ∃ B : symmetricDegrees J L →ₗ[ℂ] symmetricDegrees J L,
      (∀ x,G (B x)=x) ∧ (∀ y,B (G y)=y) ∧
        ∀ x,(∑ a,‖(B x).val a‖^2)≤4*∑ a,‖x.val a‖^2 := by
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have e := actual_gram_lower hν hg he hs small y
    rw [hy] at e
    have z : (∑ a,‖y.val a‖^2)=0 := le_antisymm (by simpa using e)
      (sum_nonneg (fun _ _ => sq_nonneg _))
    apply Subtype.ext
    funext a
    have f := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖y.val i‖)).mp z a (mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp f)
  let E := LinearEquiv.ofBijective G ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨E.symm.toLinearMap,E.apply_symm_apply,E.symm_apply_apply,fun x => ?_⟩
  have e := actual_gram_lower hν hg he hs small (E.symm x)
  rw [show G (E.symm x)=x from E.apply_symm_apply x] at e
  exact e

theorem principal_gram_inverse {b : ℕ} {C : ℝ} (hb : L≤b)
    (hc : max 0 (degreeExponent ν g)≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ B : symmetricDegrees J L →ₗ[ℂ] symmetricDegrees J L,
      (∀ x,G (B x)=x) ∧ (∀ y,B (G y)=y) ∧
        ∀ x,(∑ a,‖(B x).val a‖^2)≤4*∑ a,‖x.val a‖^2 :=
  actual_gram_inverse hν hg he hs (principal_gram_small hb hc small he)

end
end SlabHeat3D
