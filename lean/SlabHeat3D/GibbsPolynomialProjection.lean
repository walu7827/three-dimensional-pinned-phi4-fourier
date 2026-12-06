import SlabHeat3D.GibbsGradeBand
import SlabHeat3D.FinitePolynomialSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace SlabHeat3D
open MeasureTheory Function
open scoped NNReal InnerProductSpace
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)

def polynomialInGibbs (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    parityPolySpace Ph d →ₗ[ℝ] H where
  toFun f := (physical_trial_L2 hν hg hε (show Pol d f.val from f.property).temperate).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gibbsPolynomialSpace (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) : Submodule ℝ H :=
  LinearMap.range (polynomialInGibbs hν hg hε d)

instance gibbsPolynomialSpace_finite (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    FiniteDimensional ℝ (gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε d) :=
  Module.Finite.range _

def gibbsPolynomialCutoff (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) : H →L[ℝ] H :=
  (gibbsPolynomialSpace hν hg hε d).starProjection

theorem gibbs_cutoff_fixes_polynomial (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {d f} (hf : Pol d f) :
    let V := (physical_trial_L2 hν hg hε hf.temperate).toLp f
    gibbsPolynomialCutoff hν hg hε d V=V := by
  apply Submodule.starProjection_eq_self_iff.mpr; exact ⟨⟨f,hf⟩,rfl⟩

theorem gibbs_polynomial_space_nested (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε d≤gibbsPolynomialSpace hν hg hε (d+2) := by
  rintro u ⟨f,rfl⟩
  exact ⟨⟨f.val,(show Pol d f.val from f.property).pad⟩,rfl⟩

/-- Decompose an actual parity polynomial in the Gibbs metric. The
upper component remains an ordinary polynomial and is orthogonal to
every lower-degree test of the same parity. -/
theorem gibbs_polynomial_grade_split (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {d f} (hf : Pol (d+2) f) :
    let U := gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε d
    let V := gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε (d+2)
    let F := (physical_trial_L2 hν hg hε hf.temperate).toLp f
    let Lo := gibbsPolynomialCutoff hν hg hε d F
    Lo∈U ∧ F-Lo∈V ⊓ Uᗮ := by
  intro U V F Lo
  have hLo : Lo∈U := Submodule.starProjection_apply_mem _ _
  have hF : F∈V := ⟨⟨f,hf⟩,rfl⟩
  exact ⟨hLo,V.sub_mem hF (gibbs_polynomial_space_nested hν hg hε d hLo),
    Submodule.sub_starProjection_mem_orthogonal _⟩

/-- The norm of the unprojected microscopic residual equals its norm
after the last reachable cutoff, for every slab size and every even trial. -/
theorem physical_full_residual_cutoff (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {k p} (hp : Pol (2*k) p) :
    let z := transitTrialResidual ν g ε p
    let Z := (physical_trial_L2 hν hg hε (transit_trial_residual_temperate ν g ε hp.temperate)).toLp z
    gibbsPolynomialCutoff hν hg hε (2*(k+1)) Z=Z :=
  gibbs_cutoff_fixes_polynomial hν hg hε (physical_trial_residual_degree hp)

end
end SlabHeat3D
