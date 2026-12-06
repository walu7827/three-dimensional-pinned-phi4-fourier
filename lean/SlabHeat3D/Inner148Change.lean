import SlabHeat3D.Inner148Ratio
import SlabHeat3D.Inner148TraceSize
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Ph" => Phase n M
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def traceSum148 (D : Mat) (K : ComplexSlots J 4) :=
  ∑ b : LegPair 4,traceInner148 D K b

theorem traceEval148 (K : ComplexSlots J 4) (b : LegPair 4) (x : Ph) :
    (∑ u : Four,(energyAppell U G (u ∘ readLeg b) x:ℂ)*
      (innerRatio148 U G H u (univ \ b.val):ℂ)*K u)=
    energyAppellTensor U G (traceInner148 (diff148 U G H) K b) x := by
  rw [innerFill148 b]
  refine sum_congr rfl fun y _ => ?_
  rw [traceInner148,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e : fillLegs b y z ∘ readLeg b=y := funext (fill_chosen b y z)
  have f (j : Fin 2) : fillLegs b y z (restLegs b j)=z j := congrFun (fill_rest b y z) j
  rw [e,(innerRatio148_blocks p a s _).2.2 b,f,f,mul_assoc]

/-- The entirely internal block stays constant in the phase point.
It drops out only when paired with the original source. -/
theorem innerWick148_change (K : ComplexSlots J 4) :
    ∃ c : ℂ,energyAppellTensor U H K-(fun _ => c)=
      energyAppellTensor U G K+energyAppellTensor U G (traceSum148 (diff148 U G H) K) := by
  refine ⟨∑ u : Four,(innerRatio148 U G H u univ:ℂ)*K u,?_⟩
  funext x
  rw [Pi.sub_apply,Pi.add_apply,sub_eq_iff_eq_add]
  have e : energyAppellTensor U G (traceSum148 (diff148 U G H) K) x=
      ∑ b : LegPair 4,energyAppellTensor U G (traceInner148 (diff148 U G H) K b) x := by
    simp only [traceSum148,energyAppellTensor,Finset.sum_apply,mul_sum]
    exact sum_comm
  rw [e]
  simp_rw [←traceEval148 p a s K]
  simp only [energyAppellTensor,innerLabel148_change p a s,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,add_mul,sum_add_distrib,sum_mul]
  rw [sum_comm (s:=Finset.univ (α:=Four)) (t:=Finset.univ (α:=LegPair 4))]

theorem innerRead148_change (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) (K : ComplexSlots J 4) :
    sourceRead ν 1 ε T ξ (energyAppellTensor U G K)=
      sourceRead ν 1 ε T ξ (energyAppellTensor U H K)-
      sourceRead ν 1 ε T ξ (energyAppellTensor U G (traceSum148 (diff148 U G H) K)) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  obtain ⟨z,e⟩ := innerWick148_change p a s K
  have w := source_read_sub p zero_le_one a hn ξ ht
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth U H K)) (memLp_const z)
  rw [e,return_source_constant p a hn ht,sub_zero,
    (oscillatory_reads p a hn ht ξ (k:=4)).add (wick_tensor_mem _ _ _)
      (phase_polys_mono (by decide : 2≤4) (wick_tensor_mem _ _ _))] at w
  exact eq_sub_of_add_eq w

end
end SlabHeat3D.EulerSum
