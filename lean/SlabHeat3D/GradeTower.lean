import SlabHeat3D.FrameAscent
import SlabHeat3D.TriangularDrive
import SlabHeat3D.FiniteLayerIdentity
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
variable (hn : 0<n)
variable {B : ℝ} {k : ℕ}
local notation "Hi" => layerUp hν hg he
local notation "Dt" => layerSlope hν hg he
local notation "Z" => layerInput hν hg he
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "liftF" => frameLift hν hg he

def towerRise (b : ∀ i, Frame (k+i)) (i : ℕ) :
    (Fin (b i).size → ℂ) →L[ℂ] (Fin (b (i+1)).size → ℂ) :=
  N • frameAscent hν hg he (b i) (b (i+1))

local notation "rise" => towerRise hν hg he

/-- D includes the prescribed within-level evolution and damping.
The force at every positive level is fixed by the original generator. -/
def towerSolution (B : ℝ) (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) : GradeCurve (n:=n) (M:=M) hν hg he B (k+i) where
  size := (b i).size
  a := (b i).a
  degree := (b i).degree
  grade := frame_grade hν hg he (b i)
  c := fun j t => triangularState D (rise b) f i t j
  d := fun j t => (D i (triangularState D (rise b) f i t)+triangularDrive D (rise b) f i t) j
  cont := fun j => ((continuous_apply j).comp (triangular_cont D (rise b) f hf i)).continuousOn
  slope := fun j => ((continuous_apply j).comp
    (((D i).continuous.comp (triangular_cont D (rise b) f hf i)).add
      (triangular_drive_cont D (rise b) f hf i))).continuousOn
  deriv := fun j t _ => hasDerivAt_pi.mp (triangular_derivative D (rise b) f hf i t) j
  initial := fun j => by rw [triangular_initial]; rfl

def towerDrift (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (i : ℕ) (t : ℝ) : H :=
  liftF (b i) (D i (triangularState D (rise b) f i t))

local notation "sol" => towerSolution hν hg he
local notation "drift" => towerDrift hν hg he

theorem tower_drift_cont (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) :
    Continuous (drift b D f i) :=
  (liftF (b i)).continuous.comp ((D i).continuous.comp (triangular_cont D (rise b) f hf i))

theorem tower_input (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    Z (sol B b D f hf i) t=liftF (b i) (triangularState D (rise b) f i t) := by
  rw [frame_lift_apply]
  rfl

theorem tower_slope (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    Dt (sol B b D f hf i) t=
      liftF (b i) (triangularDrive D (rise b) f i t)+drift b D f i t := by
  unfold towerDrift
  rw [←map_add,add_comm (triangularDrive D (rise b) f i t),frame_lift_apply]
  rfl

theorem tower_step (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    Dt (sol B b D f hf (i+1)) t=
      N • Hi (sol B b D f hf i) t+drift b D f (i+1) t := by
  have m (x : Fin (b (i+1)).size → ℂ) : liftF (b (i+1)) (N • x)=N • liftF (b (i+1)) x :=
    ((liftF (b (i+1))).restrictScalars ℝ).map_smul N x
  rw [tower_slope,triangular_next,towerRise,ContinuousLinearMap.smul_apply,m,frame_ascent_exact]
  rfl

end
end SlabHeat3D
