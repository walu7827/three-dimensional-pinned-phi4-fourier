import SlabHeat3D.CoincidentChart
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Ph" => Phase n M
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "Quad" => J → J → ℂ
local notation "P" => native44 U

/-- Select the connected summand of the internal block in (148).
The embedding specifies the fourth row first and then the three
position labels of (130), in any order after symmetrization. -/
theorem inside149 (e : Fin 4 ↪ Fin 6) (u : Fin 6 → J) :
    let b := univ.map e
    let h : b.Nonempty := Finset.univ_nonempty.map
    inside148 U G H u b=
      jointCumulant G (fun i x => energyChart U x (u (e i))) univ+
      double148 (pair148 U G H u) b (b.min' h) := by
  intro b h
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  rw [inside148,if_neg (by simp [b] : b.card≠2),dif_pos h,
    joint_cumulant_map e G _ Finset.univ_nonempty]
  rfl

def ordered150 (W : Root) (μ : Measure Ph) (A : Quad) (t : ℝ) (i : S) (v w : Fin 4) :=
  ∑ l,fourLabelRows W A t i v (.inr l)*
    ∑ b,fourLabelRows W A t i w b*(energyBlock149 W μ l b:ℂ)

theorem ordered150_read (hp : 0<ε) (A : Quad) (t : ℝ) (i : S) (v w : Fin 4) :
    ordered150 U G A t i v w=read149 K Δ ε (P A t v) (P A t w) i := by
  refine sum_congr rfl fun l _ => congrArg₂ (·*·) ?_ ?_
  · simp [returnMomentum,native44,vecMul,dotProduct,Fintype.sum_sum_type,
      complexChart,chartEntry,apply_ite]
  simp only [energy149_four p a s hp,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [native44,vecMul,dotProduct,complexChart,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- R17 (150) back on the energy factors of (130). A symmetric weight
reads the two surviving labels. The two small errors keep their order. -/
theorem r17_150_energy (hp : 0<ε) (A : Quad) (t : ℝ) (i : S)
    (f : Fin 4 → Fin 4 → ℂ) (hf : ∀ v w,f v w=f w v) :
    (∑ v,∑ w ∈ univ.erase v,f v w*ordered150 U G A t i v w)=
      ∑ v,∑ w ∈ univ.filter (v < ·),f v w*
        (-deriv (primitive150 U K Δ ε A v w i) t+
          (error150 Δ (P A t v) (P A t w) i+error150 Δ (P A t w) (P A t v) i)) := by
  simp_rw [ordered150_read p a s hp]
  exact labelled150 p a s A i t f hf

end
end SlabHeat3D.EulerSum
