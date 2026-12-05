import SlabHeat3D.SpatialDensity
import SlabHeat3D.PeriodicLineAction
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

theorem dispersion_cont (ν : ℝ) : Continuous (bareFrequency ν) := by
  unfold bareFrequency limitingNormalMass
  fun_prop

include hν in
theorem line_symbol_cont (u : ℝ) (i j : Bool) :
    Continuous (fun x => lineSymbol ν u x i j) := by
  have w : Continuous (fun x => (bareFrequency ν x:ℂ)) := Complex.continuous_ofReal.comp (dispersion_cont ν)
  have a (i : Bool) : Continuous (fun x => inverseScale (bareFrequency ν x) i) := by
    unfold inverseScale
    split
    · exact continuous_const
    · exact w.inv₀ (fun x => by exact_mod_cast (bare_frequency_pos hν x).ne')
  unfold lineSymbol polarSymbol lineRate
  dsimp only
  apply Continuous.mul _ (a j)
  apply (a i).mul
  apply continuous_finset_sum
  intro s _
  fun_prop

theorem bare_symbol_cont (ν : ℝ) (i j : Bool) :
    Continuous (fun x => bareSymbol ν x i j) := by
  have h := dispersion_cont ν
  unfold bareSymbol
  split_ifs <;> fun_prop

include hν in
/-- Both polynomials are chosen before either lattice size. -/
theorem spatial_inputs (u : ℝ) {δ : ℝ} (d : 0<δ) :
    ∃ C D : SpatialPolynomial,
      (∀ x i j,‖lineSymbol ν u x i j-slabSymbol C.terms x i j‖≤δ) ∧
      (∀ x i j,‖bareSymbol ν x i j-slabSymbol D.terms x i j‖≤δ) := by
  obtain ⟨C,c⟩ := spatial_density _ (line_symbol_cont hν u) (fun _ => rfl) d
  obtain ⟨D,b⟩ := spatial_density _ (bare_symbol_cont ν) (fun _ => rfl) d
  exact ⟨C,D,c,b⟩

end
end SlabHeat3D
