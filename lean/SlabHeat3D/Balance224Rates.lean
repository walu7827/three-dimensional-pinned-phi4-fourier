import SlabHeat3D.Balance224Clock
import SlabHeat3D.Balance224Leg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
local notation "j" => ((k+1:ℕ):ℝ)
open scoped Interval

def massRate224 (α : ℝ) (x : ℝ → X) (r : ℝ) :=
  Real.exp (-2*α*r)*(energy220 (x r) (x r)+energy220 (deriv x r) (deriv x r))

def lossRate224 (ν ℓ α : ℝ) (x : ℝ → X) (r : ℝ) :=
  ℓ*Real.exp (-2*α*r)*(energy220 (x r) (slots203 (x r) (lossBoard220 ν))+
    energy220 (deriv x r) (slots203 (deriv x r) (lossBoard220 ν)))

def work224 (α : ℝ) (x f g : ℝ → X) (r : ℝ) :=
  Real.exp (-2*α*r)*(energy220 (x r) (f r)+energy220 (deriv x r) (g r))

def boundary224 (α : ℝ) (x : ℝ → X) (r : ℝ) :=
  Real.exp (-2*α*r)*(energy220 (x r) (deriv x r)-α*energy220 (x r) (x r))

theorem mass_cont224 (α : ℝ) {x : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x)) :
    Continuous (massRate224 α x) :=
  (weight_cont224 α).mul ((continuous_energy223 cx cx).add (continuous_energy223 dx dx))

theorem loss_cont224 (ν ℓ α : ℝ) {x : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x)) :
    Continuous (lossRate224 ν ℓ α x) := by
  have h : Continuous (fun z : X => slots203 z (lossBoard220 ν)) := (grade214 (lossBoard220 ν) k).continuous
  exact ((weight_cont224 α).const_mul ℓ).mul
    ((continuous_energy223 cx (h.comp cx)).add (continuous_energy223 dx (h.comp dx)))

theorem work_cont224 (α : ℝ) {x f g : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x))
    (cf : Continuous f) (cg : Continuous g) : Continuous (work224 α x f g) :=
  (weight_cont224 α).mul ((continuous_energy223 cx cf).add (continuous_energy223 dx cg))

theorem boundary_cont224 (α : ℝ) {x : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x)) :
    Continuous (boundary224 α x) :=
  (weight_cont224 α).mul ((continuous_energy223 cx dx).sub ((continuous_energy223 cx cx).const_mul α))

theorem loss224 (lp : 0≤ℓ) {x : ℝ → X} (cx : Continuous x) (dx : Continuous (deriv x)) :
    0≤loss222 ν ℓ B α x ∧ loss222 ν ℓ B α x≤ℓ*sup224 p*j*mass222 B α x := by
  change 0≤(∫ r in Icc (0:ℝ) B,lossRate224 ν ℓ α x r) ∧
    (∫ r in Icc (0:ℝ) B,lossRate224 ν ℓ α x r)≤
      ℓ*sup224 p*j*(∫ r in Icc (0:ℝ) B,massRate224 α x r)
  constructor
  · exact integral_nonneg fun r => mul_nonneg (mul_nonneg lp (Real.exp_pos _).le)
      (add_nonneg (legs224 p (x r)).1 (legs224 p (deriv x r)).1)
  rw [←integral_const_mul]
  refine integral_mono (loss_cont224 ν ℓ α cx dx).integrableOn_Icc
    (((mass_cont224 α cx dx).const_mul (ℓ*sup224 p*j)).integrableOn_Icc) ?_
  intro r
  change lossRate224 ν ℓ α x r≤ℓ*sup224 p*j*massRate224 α x r
  exact (mul_le_mul_of_nonneg_left (add_le_add (legs224 p (x r)).2 (legs224 p (deriv x r)).2)
    (mul_nonneg lp (Real.exp_pos (-2*α*r)).le)).trans_eq (by unfold massRate224; ring)

end
end SlabHeat3D.EulerSum
