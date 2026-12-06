import SlabHeat3D.Parts152Integral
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
local notation "P" => native44 U
local notation "C" => primitive150 U K Δ ε
open Matrix

/-- The two ordered energy contractions from (130) with the same
surviving rows. Label multiplicities are retained even for equal rows. -/
def pair152 (W : Root) (μ : Measure (Phase n M)) (A : Mat)
    (v w y z : Fin 4) (L T ξ : ℝ) : Mat :=
  Matrix.of (lift151 W A y z (fun t i =>
    ordered150 W μ A t i v w+ordered150 W μ A t i w v) L T ξ)

def error152 (W H X : Root) (e : ℝ) (A : Mat) (v w y z : Fin 4) (L T ξ : ℝ) : Mat :=
  ends152 W H X e A v w y z L T ξ+
  Matrix.of (lift151 W A y z (ordered152 W X A v w) L T ξ)

theorem pair152_split (hp : 0<ε) (A : Mat) (v w y z : Fin 4) (L T ξ : ℝ) :
    pair152 U (gibbs n M ν 1 ε) A v w y z L T ξ=
      Matrix.of (main151 U K Δ ε A v w y z L T ξ)+
      Matrix.of (lift151 U A y z (ordered152 U Δ A v w) L T ξ) := by
  ext b c
  let f := fun t i => -deriv (C A v w i) t
  let g := ordered152 U Δ A v w
  have x := point152_cont U A y z f (fun i => (deriv151_cont p a s A v w i).neg) ξ b c
  have r := point152_cont U A y z g (ordered152_cont U Δ A v w) ξ b c
  change (∫ t in Icc L T,portPhase ξ t*∑ i,
    (ordered150 U (gibbs n M ν 1 ε) A t i v w+ordered150 U (gibbs n M ν 1 ε) A t i w v)*
      (P A t y i b*P A t z i c))=
    (∫ t in Icc L T,point152 U A y z f ξ t b c)+
    ∫ t in Icc L T,point152 U A y z g ξ t b c
  rw [←integral_add x.integrableOn_Icc r.integrableOn_Icc]
  simp only [ordered150_read p a s hp,exchange150 p a s A v w,add_mul,
    sum_add_distrib,mul_add,point152,of_apply,f,g,ordered152]

theorem r17_152_pair (hp : 0<ε) (A : Mat) (v w y z : Fin 4) {L T : ℝ} (u : L≤T) (ξ : ℝ) :
    let Q := q152 U K Δ ε A v w y z L T ξ
    pair152 U (gibbs n M ν 1 ε) A v w y z L T ξ=
      generator152 U Q+((ξ:ℂ)*Complex.I) • Q+error152 U K Δ ε A v w y z L T ξ := by
  rw [pair152_split p a s hp,parts152 p a s A v w y z u ξ]
  exact add_assoc _ _ _

end
end SlabHeat3D.EulerSum
