import SlabHeat3D.MixedTripleMean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
variable {R : ℝ}

open Fin.CommRing

/-- The same permutation acts on the two position legs. The third
leg has its own shift and physical component. -/
def shiftedSite44 (s : Bool) (d : RelativeStep) : S ≃ S :=
  (Equiv.addRight (wrapStep n M d)).trans (if s then mirrorSite.symm else Equiv.refl _)

theorem shifted_index44 (s : Bool) (d : RelativeStep) (c : Bool) (i : S) :
    (side44 s).symm (energyIndex c (i+wrapStep n M d))=
      energyIndex c (shiftedSite44 s d i) := by
  cases s <;> cases c <;> rfl

theorem shifted_chart44 (B : Root) (s : Bool) (d : RelativeStep) (c : Bool) (i : S) (j : J) :
    ((fun b => leg44 d c i (side44 s b)) ᵥ* complexChart B⁻¹) j=
      (lagRow44 B c (shiftedSite44 s d i) j:ℂ) := by
  have h (b : J) : energyIndex c (i+wrapStep n M d)=side44 s b ↔
      energyIndex c (shiftedSite44 s d i)=b := by
    rw [←shifted_index44,Equiv.symm_apply_eq]
  simp only [Matrix.vecMul,dotProduct,leg44,h,ite_mul,one_mul,zero_mul,sum_ite_eq,
    Finset.mem_univ,if_true]
  rfl

theorem pattern_tensor44 (B : Root) (d : Pattern44) (r : ℕ) (s : Bool) :
    let X := (d.graph (n:=n) (M:=M) r s).right (complexChart B⁻¹)
    X.tensor=mixedSlots (lagRow44 B false ∘ shiftedSite44 s d.edge.step)
      (lagRow44 B d.y.1 ∘ shiftedSite44 s d.y.2.step)
      ((WickDiagram.afterThree (k:=1) X).baseTensor ()) := by
  intro X
  funext b
  rw [three_factor (k:=1) X () ⟨rfl,rfl,rfl⟩,mixedSlots,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have e (j : Fin 4) (z : J) :
      X.row j i z=(lagRow44 B (d.component j) (shiftedSite44 s (d.step j) i) z:ℂ) :=
    shifted_chart44 B s (d.step j) (d.component j) i z
  simp only [WickDiagram.firstThree,e,attachLeg,slotTail,Function.comp_apply,mul_assoc]
  rfl

def patternCost44 (ν K C : ℝ) :=
  (Nat.factorial 4:ℝ)*(26*(mixedCost44 ν C*(1/ν^2)^2))*
    tailCost Unit Empty 1 (max K (K*(1+1/ν)+K*(1+1/ν)))

theorem pattern_power44 {K C : ℝ} (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (d : Pattern44) (r : ℕ) (s : Bool) (bd : (d.graph (n:=n) (M:=M) r s).Bounded K) :
    slabPower H (harmonicMean U R ((d.graph r s).test U))≤patternCost44 ν K C/R := by
  have p : 0≤1+1/ν := by positivity
  have b : ‖energyOp (complexChart U⁻¹)‖≤1+1/ν :=
    energy_op_bound _ p fun z => coeff_of_square p
      (array_bound_complex (inverse_chart_bound hν zero_le_one he hs) z)
  have h := pattern_tensor44 U d r s
  dsimp only at h
  rw [diagram_inverse_chart hν he hs,h]
  exact mixed_mean_power (k:=1) hν he hs (shiftedSite44 s d.edge.step)
    (shiftedSite44 s d.y.2.step) d.y.1 hR hc decay _
    (three_tail_mass (k:=1) ((d.graph r s).right (complexChart U⁻¹)) ()
      ⟨rfl,rfl,rfl⟩ (d.ok (n:=n) (M:=M) r s) (bd.right b))

end
end SlabHeat3D.EulerSum
