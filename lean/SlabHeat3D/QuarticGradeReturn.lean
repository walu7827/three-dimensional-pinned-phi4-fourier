import SlabHeat3D.QuarticGradeAscent

namespace SlabHeat3D
open MeasureTheory Function
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε

/-- Momentum differentiation changes sign under physical reversal. -/
theorem quartic_ascent_reversal {a : Ph → ℝ} (ha : HasTemperateGrowth a) (x : Ph) :
    quarticAscent (a ∘ momentumReverse) (momentumReverse x)= -quarticAscent a x := by
  let J := momentumReversalLinear n M
  have hh (i : Site n M) : momentumD i (a ∘ momentumReverse) (momentumReverse x)= -momentumD i a x := by
    have jx : J (J x)=x := by change (x.1,- -x.2)=x; simp
    have jv : J (momentumDirection i)= -momentumDirection i := by
      apply Prod.ext <;> simp [J,momentumReversalLinear,momentumDirection]
    change fderiv ℝ (a ∘ J) (J x) (momentumDirection i)= -fderiv ℝ a x (momentumDirection i)
    rw [fderiv_comp (J x) (ha.1.differentiable (by simp) _) J.differentiableAt,
      ContinuousLinearMap.comp_apply,J.fderiv,jv,jx,map_neg]
  unfold quarticAscent; simp only [hh,mul_neg,Finset.sum_neg_distrib]; rfl

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

private theorem quartic_grade_pair {p q a : Ph → ℝ} {c : ℝ}
    (ha : GibbsEvenGrade ν g ε 2 a) (hq : Pol 2 q) (hp : HasTemperateGrowth p) :
    (∫ x,a x*(q x+c*p x) ∂G)=c*∫ x,a x*p x ∂G := by
  have h := ha.2 1 (by decide) q hq
  have eq (x : Ph) : a x*(q x+c*p x)=a x*q x+c*(a x*p x) := by ring
  simp_rw [eq]
  rw [integral_add (f:=fun x => a x*q x) (g:=fun x => c*(a x*p x))
    (physical_temperate_integrable hν hg hε (ha.1.temperate.mul hq.temperate)).1
    ((physical_temperate_integrable hν hg hε (ha.1.temperate.mul hp)).1.const_mul _),
    h,zero_add,integral_const_mul]

/-- The exact interacting first ascent and first descent on the real
polynomial core. The descent carries the opposite sign and the same n ε. -/
theorem physical_quadratic_fourth_pairings (hn : 0<n) {q a : Ph → ℝ} (hq : Pol 2 q)
    (ha : GibbsEvenGrade ν g ε 2 a) :
    let C := ((n:ℝ)*ε)*(∫ x,a x*quarticAscent q x ∂G)
    (∫ x,a x*transitK ν g ε q x ∂G)=C ∧ (∫ x,q x*transitK ν g ε a x ∂G)= -C := by
  let J := momentumReversalLinear n M
  let b := transitK ν g 0 q
  let c := (n:ℝ)*ε
  have hb : Pol 2 b := (physical_harmonic_generator_degree ν g 0 hq).scale _
  have hs := (physical_quartic_ascent_degree hq).temperate
  have qr : Pol 2 (q ∘ momentumReverse) := hq.comp_linear J
  let b' := (transitK ν g 0 (q ∘ momentumReverse)) ∘ momentumReverse
  have hbr : Pol 2 b' := ((physical_harmonic_generator_degree ν g 0 qr).scale (-(n:ℝ))).comp_linear J
  have eq (f : Ph → ℝ) (x : Ph) : transitK ν g ε f x=transitK ν g 0 f x+c*quarticAscent f x := by
    unfold transitK; rw [physical_generator_quartic_split ν g ε]; dsimp only [c]; ring
  dsimp only
  constructor
  · simp_rw [eq]; exact quartic_grade_pair hν hg hε ha hb hs
  · rw [show (∫ x,q x*transitK ν g ε a x ∂G)=∫ x,(transitK ν g ε (q ∘ momentumReverse) (momentumReverse x))*a x ∂G
       from physical_transit_core_adjoint hν hg hε hn hq.temperate ha.1.temperate]
    have e (x : Ph) : (transitK ν g ε (q ∘ momentumReverse) (momentumReverse x))*a x=
        a x*(b' x+(-c)*quarticAscent q x) := by
      rw [eq,quartic_ascent_reversal hq.temperate]; dsimp only [b',Function.comp_apply]; ring
    simp_rw [e]; rw [quartic_grade_pair hν hg hε ha hbr hs]; ring

end
end SlabHeat3D
