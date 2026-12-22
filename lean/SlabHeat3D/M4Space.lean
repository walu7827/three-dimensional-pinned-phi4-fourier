import SlabHeat3D.QuarticGradeAscent
import SlabHeat3D.EffectiveMatrix
import SlabHeat3D.GibbsFaithful

/-!
# M4: the polynomial spaces of the growing-degree test on the Gibbs space

Paper, technical.tex, "A growing-degree test and a finite minimization":
the generator `𝒦=-nL` acts on the finite polynomial spaces of `L²(μ)`.
Here we realize `𝒦` as a linear map from the Gibbs polynomial space of
degree `d` to that of degree `d+2`. The realization is well defined because
the Gibbs density is everywhere positive, so a polynomial is determined by
its class in `L²(μ)`.
-/

namespace SlabHeat3D
open MeasureTheory Function
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)

theorem polynomialInGibbs_injective (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    Injective (polynomialInGibbs (n:=n) (M:=M) hν hg hε d) := by
  intro f k e
  have hf : Pol d f.val := f.property
  have hk : Pol d k.val := k.property
  exact Subtype.ext (real_trial_faithful hν hg hε hf.temperate hk.temperate e)

/-- `𝒦=-nL` on polynomial functions of degree `d`, as a linear map to degree `d+2`. -/
def transitKPoly (ν g ε : ℝ) (d : ℕ) : parityPolySpace Ph d →ₗ[ℝ] parityPolySpace Ph (d+2) where
  toFun f := ⟨transitK ν g ε f.val,physical_transitK_degree ν g ε (show Pol d f.val from f.property)⟩
  map_add' f k := by
    apply Subtype.ext; funext x
    have hf : Pol d f.val := f.property
    have hk : Pol d k.val := k.property
    show transitK ν g ε (fun y => f.val y+k.val y) x=transitK ν g ε f.val x+transitK ν g ε k.val x
    simp only [transitK,generator_add' ν g ε 0 hf.temperate hk.temperate x]; ring
  map_smul' c f := by
    apply Subtype.ext; funext x
    have hf : Pol d f.val := f.property
    show transitK ν g ε (fun y => c*f.val y) x=c*transitK ν g ε f.val x
    simp only [transitK,generator_smul' ν g ε 0 c hf.temperate x]; ring

/-- The polynomial functions of degree `d` are the Gibbs polynomial space. -/
def polyGibbsEquiv (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    parityPolySpace Ph d ≃ₗ[ℝ] gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε d :=
  LinearEquiv.ofInjective _ (polynomialInGibbs_injective hν hg hε d)

/-- **`𝒦` on the Gibbs polynomial spaces**, `degree d → degree d+2`. -/
def gibbsK (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε d →ₗ[ℝ] gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε (d+2) :=
  (polyGibbsEquiv hν hg hε (d+2)).toLinearMap ∘ₗ transitKPoly ν g ε d ∘ₗ
    (polyGibbsEquiv hν hg hε d).symm.toLinearMap

/-- On a polynomial `f` of degree `d`, `gibbsK` is the class of `𝒦f`. -/
theorem gibbsK_apply (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {d : ℕ} {f : Ph → ℝ} (hf : Pol d f) :
    (gibbsK hν hg hε d ⟨(physical_trial_L2 hν hg hε hf.temperate).toLp f,⟨⟨f,hf⟩,rfl⟩⟩ : H)=
      (physical_trial_L2 hν hg hε (physical_transitK_degree ν g ε hf).temperate).toLp (transitK ν g ε f) := by
  have e : (polyGibbsEquiv hν hg hε d).symm ⟨(physical_trial_L2 hν hg hε hf.temperate).toLp f,⟨⟨f,hf⟩,rfl⟩⟩=
      ⟨f,hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [gibbsK,LinearMap.coe_comp,LinearEquiv.coe_coe,comp_apply,e]
  rfl

end
end SlabHeat3D
