import SlabHeat3D.WickActions
import SlabHeat3D.PhysicalInsertion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

/-- Summing out a chosen labelled occurrence works for a nonsymmetric
row tensor. All remaining labels retain their own rows. -/
theorem split_occurrence {I : Type*} [Fintype I] (r : Fin (k+1))
    (g : I → (Fin k → I) → ℂ) :
    (∑ a : Fin (k+1) → I,g (a r) (a ∘ pairedTail r))=∑ t,∑ j,g j t := by
  let p := Equiv.swap (0 : Fin (k+1)) r
  have e (a : Fin (k+1) → I) : (slotPerm p a) ∘ pairedTail r=slotTail a :=
    funext fun i => congrArg a (Equiv.swap_apply_self 0 r i.succ)
  have h (a : Fin (k+1) → I) : slotPerm p a r=a 0 :=
    congrArg a (Equiv.swap_apply_right 0 r)
  rw [←Equiv.sum_comp (slotPerm p)]
  simp_rw [e,h]
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => I)),Fintype.sum_prod_type,
    sum_comm]
  change (∑ t,∑ j,g (slotCons j t 0) (slotTail (slotCons j t)))=_
  simp

theorem prod_occurrence (r : Fin (k+1)) (z : Fin (k+1) → ℂ) :
    (∏ j,z j)=z r*∏ j,z (pairedTail r j) := by
  rw [←mul_prod_erase univ z (mem_univ r),←paired_tail_map,prod_map]

theorem remove_position (μ : Measure Ph) [IsProbabilityMeasure μ]
    (a : Fin (k+1) → J) (x d : Ph) :
    fderiv ℝ (energyAppell 1 μ a) x d=
      ∑ r,energyLeg 1 (a r) d*energyAppell 1 μ (a ∘ pairedTail r) x := by
  refine (linear_appell_direction (fun r => energyLeg 1 (a r)) μ univ x d).trans ?_
  apply sum_congr rfl
  intro r _
  rw [←paired_tail_map,appell_map]
  rfl

/-- One summand at fixed vertex labels, with all open coordinates
still summed. The scalar z holds the internal edges and weights. -/
def rowWick (μ : Measure Ph) (R : Fin k → J → ℂ) (z : ℂ) :=
  energyAppellTensor 1 μ (fun a => z*∏ i,R i (a i))

theorem row_growth (μ : Measure Ph) (R : Fin k → J → ℂ) (z : ℂ) :
    TG (rowWick μ R z) := energy_tensor_growth _ _ _

theorem row_direction (μ : Measure Ph) [IsProbabilityMeasure μ]
    (R : Fin (k+1) → J → ℂ) (z : ℂ) (d : Ph) :
    wickD d (rowWick μ R z)=fun x =>
      ∑ r,rowWick μ (R ∘ pairedTail r) (z*(∑ j,R r j*(energyLeg 1 j d:ℂ))) x := by
  let K := fun a : Fin (k+1) → J => z*∏ i,R i (a i)
  let p := fun a x => (energyAppell 1 μ a x:ℂ)*K a
  have h (a) : TG (p a) := (Complex.ofRealCLM.hasTemperateGrowth.comp
    (energy_appell_growth 1 μ a)).mul (Function.HasTemperateGrowth.const _)
  change wickD d (fun x => ∑ a,p a x)=_
  rw [wickD_sum _ _ h]
  funext x
  simp only [p,wickD_term d (energy_appell_growth 1 μ _),remove_position,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  let g := fun j t => ((energyLeg 1 j d:ℂ)*(energyAppell 1 μ t x:ℂ))*
    (z*(R r j*∏ i,R (pairedTail r i) (t i)))
  simp only [K,prod_occurrence r]
  refine (split_occurrence r g).trans ?_
  simp only [g,rowWick,energyAppellTensor,Function.comp_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem row_direction_empty (μ : Measure Ph) [IsProbabilityMeasure μ]
    (R : Fin 0 → J → ℂ) (z : ℂ) (d : Ph) :
    wickD d (rowWick μ R z)=fun _ => 0 := by
  have e : rowWick μ R z=fun _ => z := by
    funext x
    have a (t : Fin 0 → J) : energyAppell 1 μ t x=1 := by
      have h := congrFun (appell_normalization μ (fun j y => energyChart 1 y (t j)) x) ∅
      rw [subset_product_empty] at h
      simpa [energyAppell,labelMoment,labelProduct] using h
    simp [rowWick,energyAppellTensor,a]
  rw [e]
  funext x
  simp [wickD]

end
end SlabHeat3D.EulerSum
