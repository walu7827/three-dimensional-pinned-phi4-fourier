import SlabHeat3D.Parts152Orders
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
open Matrix

def term152 (W : Root) (μ : Measure (Phase n M)) (A : Mat)
    (L T ξ : ℝ) (v w y z : Fin 4) : Mat :=
  Matrix.of (lift151 W A y z (fun t i => ordered150 W μ A t i v w) L T ξ)

/-- The same-site class in the original order of (130). Choose one
differentiated row, then one of the three remaining labelled rows. -/
def same152 (W : Root) (μ : Measure (Phase n M)) (A : Mat) (L T ξ : ℝ) :=
  ∑ j : Fin 4 × Fin 3,odd152 (term152 W μ A L T ξ j.1 (pairedTail j.1 j.2)
    (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1)))

theorem term152_flip (W : Root) (μ : Measure (Phase n M)) (A : Mat)
    (L T ξ : ℝ) (v w y z : Fin 4) :
    odd152 (term152 W μ A L T ξ v w y z)=odd152 (term152 W μ A L T ξ v w z y) := by
  have e : term152 W μ A L T ξ v w z y=(term152 W μ A L T ξ v w y z)ᵀ := by
    ext i j
    simp only [term152,of_apply,lift151,transpose_apply]
    simp only [mul_comm (native44 W A _ z _ i)]
  rw [e]
  ext i j
  simp only [odd152,of_apply,packetOdd,packetSym,transpose_apply]
  ring

theorem term152_join (hp : 0<ε) (A : Mat) (L T ξ : ℝ) (v w y z : Fin 4) :
    let μ := gibbs n M ν 1 ε
    pair152 U μ A v w y z L T ξ=
      term152 U μ A L T ξ v w y z+term152 U μ A L T ξ w v y z := by
  intro μ
  ext b c
  have h (v w : Fin 4) (i : S) : Continuous (fun t => ordered150 U μ A t i v w) := by
    simp only [μ,ordered150_read p a s hp,read149,returnMomentum]
    have g := native44_cont U A
    fun_prop
  have t (v w) := point152_cont U A y z _ (h v w) ξ b c
  simp only [pair152,term152,Matrix.add_apply,of_apply,lift151,add_mul,sum_add_distrib,mul_add]
  exact integral_add (t v w).integrableOn_Icc (t w v).integrableOn_Icc

theorem same152_collect (hp : 0<ε) (A : Mat) (L T ξ : ℝ) :
    let μ := gibbs n M ν 1 ε
    same152 U μ A L T ξ=
      odd152 (collect152 fun v w y z => pair152 U μ A v w y z L T ξ) := by
  intro μ
  have e (X Y : Mat) : odd152 (X+Y)=odd152 X+odd152 Y := by
    ext i j
    simp only [odd152,of_apply,packetOdd,packetSym,Matrix.add_apply]
    ring
  rw [same152,collect152_orders (fun v w y z => odd152 (term152 U μ A L T ξ v w y z))
    (term152_flip U μ A L T ξ),odd152_collect]
  simp only [μ,term152_join p a s hp,e]

theorem r17_152_identity (hp : 0<ε) (A : Mat) {L T : ℝ} (u : L≤T) (ξ : ℝ) :
    let Q := odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ)
    let E := odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ)
    same152 U (gibbs n M ν 1 ε) A L T ξ=
      generator152 U Q+((ξ:ℂ)*Complex.I) • Q+E := by
  rw [same152_collect p a s hp]
  exact r17_152_same p a s hp A u ξ

end
end SlabHeat3D.EulerSum
