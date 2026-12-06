import SlabHeat3D.PeriodicPolarFlow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

def inverseScale (w : ℝ) (i : Bool) : ℂ := if i then 1 else (w:ℂ)⁻¹

/-- The bare covariance line before R6 (53), in physical coordinates.
The two inverse energy factors include the initial covariance. -/
def lineSymbol (ν u : ℝ) (x : PacketPoint) (i j : Bool) :=
  let w := bareFrequency ν x
  inverseScale w i*polarSymbol (fun s => Complex.exp (lineRate w s*u)) i j*inverseScale w j

private theorem rebuild {w : ℝ} (hw : 0<w) (y : Bool → ℂ) (i : Bool) :
    inverseScale w i*(∑ s,energyPolar s i*energyComponent w s y)=y i := by
  have p : (w:ℂ)≠0 := by exact_mod_cast hw.ne'
  simp only [energyComponent,mul_add,sum_add_distrib,←mul_assoc,←sum_mul,polar_pair]
  cases i <;> simp [inverseScale,p]

include hν in
theorem periodic_real_symbol (v : J → ℝ) (k : SlabGrid n M) (u : ℝ) (i : Bool) :
    realGrid (shortCov B 0 u *ᵥ v) k i=
      ∑ j,lineSymbol ν u (gridPoint 0 k) i j*realGrid v k j := by
  have hw := bare_frequency_pos hν (gridPoint 0 k)
  have p : (ω k:ℂ)≠0 := by exact_mod_cast hw.ne'
  obtain ⟨q,d⟩ := bare_grid_initial hν v k
  have e : (ω k:ℂ)*realGrid (shortChart B⁻¹ *ᵥ v) k false=
      (ω k:ℂ)⁻¹*realGrid v k false := by
    rw [←q]
    field_simp
  rw [←rebuild hw (realGrid (shortCov B 0 u *ᵥ v) k) i]
  simp_rw [periodic_component hν,energyComponent,e,d]
  simp only [lineSymbol,polarSymbol,Fintype.sum_bool,inverseScale,if_true,
    Bool.false_eq_true,if_false]
  ring

end
end SlabHeat3D
