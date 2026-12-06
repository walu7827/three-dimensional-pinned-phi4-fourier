import SlabHeat3D.Down220Projection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
open scoped ContDiff Interval

include p a in
private theorem unique_generator220 {x y z : H} (b : OnGenerator ν 1 ε x y)
    (c : OnGenerator ν 1 ε x z) : y=z := by
  obtain ⟨u,v,hu,hv,e,q⟩ := b
  obtain ⟨f,g,hf,hg,i,j⟩ := c
  have eq := e.symm.trans i
  have r : u=f := by
    apply gibbs_continuous_faithful p zero_le_one a hu.1.continuous hf.1.continuous
    filter_upwards [eq] with t ht
    simpa using congrArg Complex.re ht
  have w : v=g := by
    apply gibbs_continuous_faithful p zero_le_one a hv.1.continuous hg.1.continuous
    filter_upwards [eq] with t ht
    simpa using congrArg Complex.im ht
  subst f g
  exact Lp.ext (q.trans j.symm)

variable {l : ℕ}

/-- The very same finite Gibbs frame used in balance214, including
the damping and the input at degree 2l+4. -/
def wave220 (B : ℝ) (P Q : RealPoly211) (K : ℕ) (x : SlotLevel n M l 0)
    (w : ℝ → ℂ) (cw : Continuous w) (i : ℕ) :=
  slotTower p zero_le_one a B W W⁻¹ (fun j => generator214 l K j (drift214 W ε P Q))
    (fun t => w t • x) (cw.smul continuous_const) i

/-- The actual projected block is a fixed continuous linear map of
the state. This identifies the lower term of (221) and its velocity
without differentiating any choice of Gram witnesses. -/
theorem block_state220 (B : ℝ) (P Q : RealPoly211) (K : ℕ) (x : SlotLevel n M l 0)
    (w : ℝ → ℂ) (cw : Continuous w) (i d : ℕ) (r : ℝ) :
    layerBlock p zero_le_one a (wave220 p a s B P Q K x w cw i) d r=
      project220 p a d (generatorMap213 p a s (state214 W ε P Q K x w i r)) := by
  let z := wave220 p a s B P Q K x w cw i
  have h : OnGenerator ν 1 ε (layerInput p zero_le_one a z r) (layerOutput p zero_le_one a z r) :=
    trial_on_generator p zero_le_one a univ (fun j => z.c j r) (fun j => (z.degree j).temperate)
  have eq : layerInput p zero_le_one a z r=gradeMap213 p a s (state214 W ε P Q K x w i r) := by
    rw [grade_eq213]
    exact slot_tower_input p zero_le_one a B W W⁻¹
      (fun j => generator214 l K j (drift214 W ε P Q))
      (fun t => w t • x) (cw.smul continuous_const) i r
  rw [eq] at h
  rw [←project_layer220]
  exact congrArg _ (unique_generator220 p a h (on_generator213 p a s _))

end
end SlabHeat3D.EulerSum
