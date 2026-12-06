import SlabHeat3D.SourceReadTime
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "TG" => Function.HasTemperateGrowth

local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "L" => equilibriumAction ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

local notation "S" => symmetricTensors J (k+1)

/-- The unique true observable with this leading coefficient. Uniqueness
lets consecutive applications of (178) use different degree budgets. -/
def physicalGrade (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (B : Mat)
    (x : ComplexSlots J (k+1)) : Ph → ℂ :=
  Classical.choose (any_grade_exists hν hg he B x)

theorem physical_grade_spec (B : Mat) (x : ComplexSlots J (k+1)) :
    IsGibbsGrade B γ x (physicalGrade hν hg he B x) :=
  Classical.choose_spec (any_grade_exists hν hg he B x)

theorem physical_grade_eq {B : Mat} {x : ComplexSlots J (k+1)} {f : Ph → ℂ}
    (h : IsGibbsGrade B γ x f) : physicalGrade hν hg he B x=f :=
  gibbs_grade_unique hν hg he (physical_grade_spec hν hg he B x) h

include hν hg he in
theorem grade_initial_pair {B : Mat} {y : S} {f : Ph → ℂ} (hk : 2≤k) (h : IsGibbsGrade B γ y.val f) :
    P f 0=0 := by
  have m : (fun x : Ph => (sigma x.2:ℂ)) ∈ phasePolys n M k :=
    Submodule.subset_span ⟨2,hk,_,sigma_polynomial,rfl⟩
  have z := ((reverse_grade h).2 m).2
  rw [truePair,true_source_zero hν hg he]
  simpa only [Complex.conj_ofReal,Function.comp_apply] using z

local notation "F" => sourceRead (n:=n) (M:=M) ν g ε T ξ
include hν hg he hn in
theorem grade_read_identity {B : Mat} (ht : 0≤T) (hk : 2≤k)
    (O : S →ₗ[ℂ] (Ph → ℂ)) (ho : ∀ y,IsGibbsGrade B γ y.val (O y))
    (x y m : S) (eq : harmonicTensor B y+((ξ:ℂ)*Complex.I) • y=m-x)
    {u : Ph → ℂ} (hu : TG u) :
    F (O x)=F (O m)-portPhase ξ T*P (O y) T/(V:ℂ)+(ε:ℂ)*F u+
      F (L (O y)-O (harmonicTensor B y)-(ε:ℂ) • u) := by
  have mem (a : S) := temperate_complex_mem hν hg he (grade_growth (ho a))
  have l := temperate_complex_mem hν hg he (action_growth (grade_growth (ho y)) ν g ε)
  have v := temperate_complex_mem hν hg he hu
  have p := source_read_parts hν hg he hn ξ ht (grade_growth (ho y))
  rw [grade_initial_pair hν hg he hk (ho y),sub_zero] at p
  have b : harmonicTensor B y=m-x-((ξ:ℂ)*Complex.I) • y := eq_sub_iff_add_eq.mpr eq
  have a := congrArg (fun z => F (O z)) b
  dsimp only at a
  rw [map_sub,map_sub,map_smul,source_read_sub hν hg he hn ξ ht
    ((mem m).sub (mem x)) ((mem y).const_smul _),source_read_sub hν hg he hn ξ ht (mem m) (mem x),
    source_read_smul] at a
  rw [source_read_sub hν hg he hn ξ ht (l.sub (mem (harmonicTensor B y))) (v.const_smul _),
    source_read_sub hν hg he hn ξ ht l (mem (harmonicTensor B y)),source_read_smul,a,←p]
  ring

end
end SlabHeat3D
