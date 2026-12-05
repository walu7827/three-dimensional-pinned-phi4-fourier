import SlabHeat3D.ForceSourceRows
import SlabHeat3D.ForceBulkFrequency
import SlabHeat3D.ForceFaceFrequency
import SlabHeat3D.WickTransfer
import SlabHeat3D.HarmonicTimeAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
local notation "D" => decodeEnergy W⁻¹

/-- The two external Wick labels test the entire quadratic space. -/
theorem return_pair_test (v w : J → ℝ) {f g h : Ph → ℝ}
    (a : WickStep (D v) f g) (b : WickStep (D w) g h) :
    (∫ x,f x*(chartRead W v x*chartRead W w x-v ⬝ᵥ w) ∂ρ)=∫ x,h x ∂ρ := by
  have z : WickStep (D v) (chartRead W w) (fun _ => v ⬝ᵥ w) :=
    (WickStep.linear _ _).replace (fun _ => by rw [chart_read_direction hν he hs,dotProduct_comm])
  have m := record_parts hν he hs v (a.mul z).growth
  have n' := record_parts hν he hs w b.growth
  simp_rw [(a.mul z).value] at m
  simp_rw [b.value] at n'
  have i := harmonic_integrable hν unitSpring he hs (a.next.mul z.growth)
  have j := harmonic_integrable hν unitSpring he hs (a.growth.mul z.next)
  have k := harmonic_integrable hν unitSpring he hs
    ((a.growth.mul z.growth).mul (chartRead W v).hasTemperateGrowth)
  change Integrable (fun x => g x*chartRead W w x) ρ at i
  change Integrable (fun x => f x*(v ⬝ᵥ w)) ρ at j
  change Integrable (fun x => f x*chartRead W w x*chartRead W v x) ρ at k
  rw [integral_add i j,n'] at m
  simp_rw [show ∀ x,f x*(chartRead W v x*chartRead W w x-v ⬝ᵥ w)=
    f x*chartRead W w x*chartRead W v x-f x*(v ⬝ᵥ w) from fun x => by ring]
  rw [integral_sub k j,m,add_sub_cancel_right]

/-- The fourth Wick term of :X³: Y after removing the internal pair. -/
def returnFourth (U : Root) (p q : J → ℝ) (x : Ph) :=
  recordWick U p q x-3*(p ⬝ᵥ q)*(chartRead U p x^2-p ⬝ᵥ p)

theorem return_fourth_steps (p q v w : J → ℝ) :
    let X := chartRead W p
    let Y := chartRead W q
    let a := p ⬝ᵥ v
    let b := q ⬝ᵥ v
    let c := p ⬝ᵥ w
    let d := q ⬝ᵥ w
    ∃ g,WickStep (D v) (returnFourth W p q) g ∧ WickStep (D w) g
      (fun x => (6*a*c)*(X x*Y x-p ⬝ᵥ q)+(3*(a*d+b*c))*(X x^2-p ⬝ᵥ p)) := by
  intro X Y a b c d
  have l (s r : J → ℝ) : WickStep (D r) (chartRead W s) (fun _ => s ⬝ᵥ r) :=
    (WickStep.linear _ _).replace (fun _ => chart_read_direction hν he hs s r)
  refine ⟨fun x => wickFirst (p ⬝ᵥ p) a b (X x) (Y x)-3*(p ⬝ᵥ q)*(2*X x*a),?_,?_⟩
  · have h := (wick_left_steps (p ⬝ᵥ p) (l p v) (l q v)).1
    exact h.sub ((((l p v).sq.sub (.constant _ (p ⬝ᵥ p))).scale (3*(p ⬝ᵥ q))).replace
      (fun _ => by simp [X,a]))
  · have r := l p w
    have s := l q w
    have m := (((r.sq.sub (.constant _ (p ⬝ᵥ p))).scale (3*a)).mul s).add
      ((r.cube.sub (r.scale (3*(p ⬝ᵥ p)))).mul (.constant _ b))
    have k := m.sub (((r.scale 2).mul (.constant _ a)).scale (3*(p ⬝ᵥ q)))
    exact k.replace (fun x => by dsimp only [X,Y,c,d]; ring)

end
end SlabHeat3D
