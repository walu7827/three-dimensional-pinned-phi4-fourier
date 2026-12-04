import SlabHeat3D.ForwardLaw
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem abs_four_bound (x y z v : ℝ) : |x*y*z*v|≤x^4+y^4+z^4+v^4 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x*y+z*v),sq_nonneg (x*y-z*v),
    sq_nonneg (x^2-y^2),sq_nonneg (z^2-v^2),sq_nonneg (x^2),sq_nonneg (y^2),
    sq_nonneg (z^2),sq_nonneg (v^2)]

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "P" => LagPoint n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

def driveSquare (a : P) (w : DriveSample n M) := driveField U w a^2-C₀ a.2

theorem drive_fourth (a : P) (ha : 0≤a.1) :
    Integrable (fun w => driveSquare hν hg he hs a w^4) (driveLaw n M) ∧
    (∫ w, driveSquare hν hg he hs a w^4 ∂driveLaw n M)=60*(C₀ a.2)^4 := by
  obtain ⟨i,e⟩ := drive_four hν hg he hs a a a a ha ha ha ha
  have p (v : ℝ) : v*v*v*v=v^4 := by ring
  simp only [centeredFour,p] at i e
  refine ⟨i,e.trans ?_⟩
  rw [field_kernel_eq]
  simp only [fourCovariances,GaussianReadings.squareMoment,lagKernel,sub_self,
    lag_diagonal hν hg he hs]
  ring

theorem drive_abs_four (a b c d : P) (ha : 0≤a.1) (hb : 0≤b.1) (hc : 0≤c.1) (hd : 0≤d.1) :
    (∫ w, ‖centeredFour (fun p : P => C₀ p.2) a b c d (driveField U w)‖ ∂driveLaw n M)≤
      60*(C₀ a.2)^4+60*(C₀ b.2)^4+60*(C₀ c.2)^4+60*(C₀ d.2)^4 := by
  obtain ⟨i,e⟩ := drive_fourth hν hg he hs a ha
  obtain ⟨j,f⟩ := drive_fourth hν hg he hs b hb
  obtain ⟨k,g'⟩ := drive_fourth hν hg he hs c hc
  obtain ⟨l,h⟩ := drive_fourth hν hg he hs d hd
  have m := (drive_four hν hg he hs a b c d ha hb hc hd).1.norm
  have ij : Integrable (fun w => driveSquare hν hg he hs a w^4+
    driveSquare hν hg he hs b w^4) (driveLaw n M) := i.add j
  have ijk : Integrable (fun w => driveSquare hν hg he hs a w^4+
    driveSquare hν hg he hs b w^4+driveSquare hν hg he hs c w^4) (driveLaw n M) := ij.add k
  rw [←e,←f,←g',←h,←integral_add i j,←integral_add ij k,←integral_add ijk l]
  refine integral_mono m (show Integrable (fun w => driveSquare hν hg he hs a w^4+
    driveSquare hν hg he hs b w^4+driveSquare hν hg he hs c w^4+
    driveSquare hν hg he hs d w^4) (driveLaw n M) from ijk.add l) ?_
  intro w
  dsimp only
  rw [Real.norm_eq_abs]
  exact abs_four_bound (driveSquare hν hg he hs a w) (driveSquare hν hg he hs b w)
    (driveSquare hν hg he hs c w) (driveSquare hν hg he hs d w)


end
end SlabHeat3D
