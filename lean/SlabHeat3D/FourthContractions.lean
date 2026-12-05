import SlabHeat3D.FourthTensor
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

/-- Two derivatives along the position row of the second vertex. -/
def fourthFirst (U : Root) (p q r : J → ℝ) (x : Ph) :=
  2*(p ⬝ᵥ r)*fourthPair U p q x+(q ⬝ᵥ r)*fourthPair U p p x

def fourthSecond (U : Root) (p q r : J → ℝ) (x : Ph) :=
  2*(p ⬝ᵥ r)^2*chartRead U q x+4*(p ⬝ᵥ r)*(q ⬝ᵥ r)*chartRead U p x

def fourthCross (U : Root) (p q r : J → ℝ) (x : Ph) :=
  6*(p ⬝ᵥ r)^2*fourthPair U r q x+12*(p ⬝ᵥ r)*(q ⬝ᵥ r)*fourthPair U r p x

theorem fourth_cross_steps (p q r : J → ℝ) :
    WickStep (D r) (fourthTriple W p q) (fourthFirst W p q r) ∧
    WickStep (D r) (fourthFirst W p q r) (fourthSecond W p q r) ∧
    WickStep (D r) (fourthSecond W p q r) (fun _ => 6*(p ⬝ᵥ r)^2*(q ⬝ᵥ r)) := by
  refine ⟨fourth_triple_step hν he hs p q r,?_,?_⟩
  · exact (((fourth_pair_step hν he hs p q r).scale (2*(p ⬝ᵥ r))).add
      ((fourth_pair_step hν he hs p p r).scale (q ⬝ᵥ r))).replace
      (fun _ => by unfold fourthSecond; ring)
  · exact (((fourth_linear_step hν he hs q r).scale (2*(p ⬝ᵥ r)^2)).add
      ((fourth_linear_step hν he hs p r).scale (4*(p ⬝ᵥ r)*(q ⬝ᵥ r)))).replace
      (fun _ => by ring)

theorem fourth_cross_center (p q r : J → ℝ) :
    (∫ x,fourthFirst W p q r x ∂ρ)=0 := by
  obtain ⟨i,a⟩ := return_centered_mean hν he hs p q
  obtain ⟨j,b⟩ := return_centered_mean hν he hs p p
  unfold fourthFirst fourthPair
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    a,b,mul_zero,mul_zero,add_zero]

theorem fourth_test_steps (r v w : J → ℝ) :
    let y := fun x => (v ⬝ᵥ r)*chartRead W w x+(w ⬝ᵥ r)*chartRead W v x
    WickStep (D r) (fourthPair W v w) y ∧
      WickStep (D r) y (fun _ => 2*(v ⬝ᵥ r)*(w ⬝ᵥ r)) := by
  refine ⟨fourth_pair_step hν he hs v w r,?_⟩
  exact (((fourth_linear_step hν he hs w r).scale (v ⬝ᵥ r)).add
    ((fourth_linear_step hν he hs v r).scale (w ⬝ᵥ r))).replace (fun _ => by ring)

/-- Leibniz with a quadratic test. The first and last terms of the
third derivative have centered factors. -/
theorem fourth_product_steps {u : Ph} {f g h X Y : Ph → ℝ} {k z : ℝ}
    (a : WickStep u f g) (b : WickStep u g h) (c : WickStep u h (fun _ => k))
    (d : WickStep u X Y) (l : WickStep u Y (fun _ => z)) :
    ∃ A B,WickStep u (fun x => f x*X x) A ∧ WickStep u A B ∧
      WickStep u B (fun x => k*X x+3*(h x*Y x)+(3*z)*g x) := by
  refine ⟨_,_,a.mul d,(b.mul d).add (a.mul l),?_⟩
  exact (((c.mul d).add (b.mul l)).add
    ((b.mul l).add (a.mul (.constant _ z)))).replace (fun _ => by ring)

end
end SlabHeat3D
