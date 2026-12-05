import SlabHeat3D.ForceHartreeScore
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

open Matrix

/-- R7 (58) must control the absolute row and column sums of this
matrix along the original interpolation, with one factor ε. -/
def forceStaticDifference (U : Root) (c : Field n M) (ν ε : ℝ) (i j : I) :=
  (∫ x,centeredCubic c i x*x.1 j ∂gibbs n M ν 1 ε)-
  (∫ x,centeredCubic c i x*x.1 j ∂referenceGibbs U)

theorem force_cubic_momentum_zero (c : Field n M) (i j : I) :
    (∫ x,centeredCubic c i x*x.2 j ∂G)=0 := by
  let f := fun x : Ph => centeredCubic c i x*x.2 j
  have m : TG f := (centered_cubic_growth c i).mul (phase_momentum_temperate j)
  have r := momentumReverse_gibbs (n:=n) (M:=M) ν 1 ε
  have a : (∫ x,f (momentumReverse x) ∂G)=∫ x,f x ∂G := by
    rw [←integral_map r.aemeasurable m.1.continuous.measurable.aestronglyMeasurable,r.map_eq]
  have b (x : Ph) : f (momentumReverse x)= -f x := by simp [f,momentumReverse,centeredCubic]
  simp_rw [b,integral_neg] at a
  change (∫ x,f x ∂G)=0
  linarith

theorem force_static_row (i : I) (q : J → ℝ) :
    (∫ x,centeredCubic C i x*chartRead W q x ∂G)=
      ∑ j,forceStaticDifference W C ν ε i j*(W *ᵥ (fun a => q (.inl a))) j := by
  let y := W *ᵥ (fun a => q (.inl a))
  have h (x : Ph) : chartRead W q x=
      (∑ j,x.1 j*y j)+(∑ j,x.2 j*q (.inr j)) := by
    rw [chart_read_value,dotProduct_comm,dotProduct,Fintype.sum_sum_type]
    congr 1
    change (W *ᵥ x.1) ⬝ᵥ (fun j => q (.inl j))=x.1 ⬝ᵥ y
    rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,forward_root_symmetric hν unitSpring he hs,
      dotProduct_comm]
  have a (j) : Integrable (fun x => centeredCubic C i x*x.1 j*y j) G :=
    ((physical_temperate_integrable hν unitSpring he
      ((centered_cubic_growth C i).mul (phase_position_temperate j))).1).mul_const _
  have b (j) : Integrable (fun x => centeredCubic C i x*x.2 j*q (.inr j)) G :=
    ((physical_temperate_integrable hν unitSpring he
      ((centered_cubic_growth C i).mul (phase_momentum_temperate j))).1).mul_const _
  simp_rw [h,mul_add,mul_sum,←mul_assoc]
  rw [integral_add (integrable_finset_sum _ fun j _ => a j) (integrable_finset_sum _ fun j _ => b j),
    integral_finset_sum _ (fun j _ => a j),integral_finset_sum _ (fun j _ => b j)]
  simp only [integral_mul_const,force_cubic_momentum_zero,zero_mul,sum_const_zero,add_zero,
    forceStaticDifference,force_harmonic_zero hν he hs,sub_zero,y]

/-- K_H μ(qqᵀ)+ε μ(χqᵀ)=I tested after the two physical chart
changes. Momentum and mixed blocks have disappeared exactly. -/
theorem force_gap_ward (p q : J → ℝ) :
    forceGap W ν ε p q= -ε*((D p).1 ⬝ᵥ
      (Matrix.of (forceStaticDifference W C ν ε) *ᵥ (W *ᵥ (fun a => q (.inl a))))) := by
  have m (i) : Integrable (fun x => (D p).1 i*(centeredCubic C i x*chartRead W q x)) G :=
    ((physical_temperate_integrable hν unitSpring he
      ((centered_cubic_growth C i).mul (chartRead W q).hasTemperateGrowth)).1).const_mul _
  rw [force_gap_score hν he hs]
  simp_rw [cubicDirection,sum_mul,mul_assoc ((D p).1 _)]
  rw [integral_finset_sum univ (fun i _ => m i)]
  simp_rw [integral_const_mul,force_static_row hν he hs]
  rfl

end
end SlabHeat3D
