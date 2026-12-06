import SlabHeat3D.Parts152Rate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
local notation "C" => primitive150 U K Δ ε
open Matrix

def q152 (W H X : Root) (e : ℝ) (A : Mat) (v w y z : Fin 4) (L T ξ : ℝ) : Mat :=
  Matrix.of (lift151 W A y z (coeff152 W H X e A v w) L T ξ)

def ends152 (W H X : Root) (e : ℝ) (A : Mat) (v w y z : Fin 4) (L T ξ : ℝ) : Mat :=
  point152 W A y z (coeff152 W H X e A v w) ξ L-
  point152 W A y z (coeff152 W H X e A v w) ξ T

/-- The sign in (150) gives lower minus upper. The derivative of the
frequency factor contributes positive iξ on the generator side. -/
theorem parts152 (A : Mat) (v w y z : Fin 4) {L T : ℝ} (u : L≤T) (ξ : ℝ) :
    let Q := q152 U K Δ ε A v w y z L T ξ
    Matrix.of (main151 U K Δ ε A v w y z L T ξ)=
      generator152 U Q+((ξ:ℂ)*Complex.I) • Q+ends152 U K Δ ε A v w y z L T ξ := by
  intro Q
  ext b c
  let F := point152 U A y z (coeff152 U K Δ ε A v w) ξ
  let R := point152 U A y z (fun t i => -deriv (C A v w i) t) ξ
  let r := (ξ:ℂ)*Complex.I
  have e := point152_cont U A y z _ (coeff152_cont p a s A v w) ξ
  have x : Continuous (fun t => r*F t b c) := continuous_const.mul (e b c)
  have g := generator152_cont U F e b c
  have h : Continuous (fun t => R t b c) :=
    point152_cont U A y z _ (fun i => (deriv151_cont p a s A v w i).neg) ξ b c
  have d (t) : HasDerivAt (fun t => F t b c)
      (r*F t b c+generator152 U (F t) b c-R t b c) t :=
    point152_deriv p a s A v w y z ξ t b c
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (((x.add g).sub h).intervalIntegrable L T)
  have xg : IntegrableOn (fun t => r*F t b c+generator152 U (F t) b c) (Icc L T) :=
    x.integrableOn_Icc.add g.integrableOn_Icc
  rw [intervalIntegral.integral_of_le u,←integral_Icc_eq_integral_Ioc,
    integral_sub xg h.integrableOn_Icc,
    integral_add x.integrableOn_Icc g.integrableOn_Icc,integral_const_mul,
    generator152_integral U F e] at q
  change r*Q b c+generator152 U Q b c-(∫ t in Icc L T,R t b c)=F T b c-F L b c at q
  change (∫ t in Icc L T,R t b c)=generator152 U Q b c+r*Q b c+(F L b c-F T b c)
  linear_combination -q

end
end SlabHeat3D.EulerSum
