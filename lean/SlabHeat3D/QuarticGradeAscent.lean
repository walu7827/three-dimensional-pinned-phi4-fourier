import SlabHeat3D.GibbsPolynomialProjection

namespace SlabHeat3D
open MeasureTheory Function
open scoped NNReal InnerProductSpace
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)

def gibbsNextGrade (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) : Submodule ℝ H :=
  gibbsPolynomialSpace hν hg hε (d+2) ⊓ (gibbsPolynomialSpace hν hg hε d)ᗮ

instance gibbsNextGrade_finite (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) :
    FiniteDimensional ℝ (gibbsNextGrade (n:=n) (M:=M) hν hg hε d) := by
  apply FiniteDimensional.of_injective (Submodule.inclusion (show gibbsNextGrade hν hg hε d≤
    gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε (d+2) from inf_le_left))
  exact Submodule.inclusion_injective _

/-- Actual orthogonal degree d+2 within a fixed parity sector. -/
def gibbsGradeProjection (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℕ) : H →L[ℝ] H :=
  (gibbsNextGrade hν hg hε d).starProjection

theorem gibbs_project_next_grade (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {d f} (hf : Pol (d+2) f) :
    let F := (physical_trial_L2 hν hg hε hf.temperate).toLp f
    gibbsGradeProjection hν hg hε d F=F-gibbsPolynomialCutoff hν hg hε d F := by
  intro F
  obtain ⟨hl,hh⟩ := gibbs_polynomial_grade_split hν hg hε hf
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hh
  intro w hw
  rw [sub_sub_cancel]
  exact Submodule.inner_right_of_mem_orthogonal hl hw.2

theorem gibbs_next_grade_kills_lower (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {d f} (hf : Pol d f) :
    let F := (physical_trial_L2 hν hg hε hf.temperate).toLp f
    gibbsGradeProjection hν hg hε d F=0 := by
  dsimp only
  rw [gibbs_project_next_grade hν hg hε hf.pad,gibbs_cutoff_fixes_polynomial hν hg hε hf,sub_self]

/-- For every physical quadratic the entire fourth-grade part comes
from the on-site cubic force. Both projected terms use the same genuine
interacting Gibbs inner product; the harmonic dynamics is never used
to replace that measure. -/
theorem physical_quadratic_fourth_ascent (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {f} (hf : Pol 2 f) :
    let K := transitK ν g ε f
    let S := quarticAscent f
    let k := (physical_trial_L2 hν hg hε (physical_transitK_degree ν g ε hf).temperate).toLp K
    let v := (physical_trial_L2 hν hg hε (physical_quartic_ascent_degree hf).temperate).toLp S
    gibbsGradeProjection hν hg hε 2 k=((n:ℝ)*ε) • gibbsGradeProjection hν hg hε 2 v := by
  intro K S k v
  let b := transitK ν g 0 f
  have hB : Pol 2 b := (physical_harmonic_generator_degree ν g 0 hf).scale (-(n:ℝ))
  let B := (physical_trial_L2 hν hg hε hB.temperate).toLp b
  have e : k=B+((n:ℝ)*ε) • v := by
    have hb := physical_trial_L2 hν hg hε hB.temperate
    have hv := physical_trial_L2 hν hg hε (physical_quartic_ascent_degree hf).temperate
    apply (MemLp.toLp_eq_toLp_iff _ (hb.add (hv.const_smul ((n:ℝ)*ε)))).mpr
    apply ae_of_all
    intro x
    change -(n:ℝ)*generator ν g ε 0 f x= -(n:ℝ)*generator ν g 0 0 f x+((n:ℝ)*ε)*quarticAscent f x
    rw [physical_generator_quartic_split ν g ε]; ring
  rw [e,map_add,map_smul,show gibbsGradeProjection hν hg hε 2 B=0 from gibbs_next_grade_kills_lower hν hg hε hB,zero_add]

end
end SlabHeat3D
