import SlabHeat3D.BareNormalProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

theorem bare_trace_time (A : Sq) (B : ℝ → Sq) (L : ℝ)
    (c : ∀ i j,Continuous (fun t => B t i j)) :
    IntegrableOn (fun t => perSiteTrace (A*B t)) (Ioc 0 L) ∧
    (∫ t in Ioc 0 L,perSiteTrace (A*B t))=
      perSiteTrace (A*Matrix.of (fun i j => ∫ t in Ioc 0 L,B t i j)) := by
  have u (i j) : IntegrableOn (fun t => A i j*B t j i) (Ioc 0 L) :=
    (continuous_const.mul (c j i)).integrableOn_Ioc
  have v (i) := integrable_finset_sum univ (fun j _ => u i j)
  simp only [perSiteTrace,Matrix.mul_apply,Matrix.of_apply]
  refine ⟨(integrable_finset_sum univ (fun i _ => v i)).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ (fun i _ => v i)]
  simp_rw [integral_finset_sum _ (fun j _ => u _ j),integral_const_mul]

theorem bare_wick_time (A : Sq) (B : ℝ → Sq) (L : ℝ)
    (c : ∀ i j,Continuous (fun t => B t i j)) :
    IntegrableOn (fun t => normalWickPair A (B t)) (Ioc 0 L) ∧
    (∫ t in Ioc 0 L,normalWickPair A (B t))=
      normalWickPair A (fun i j => ∫ t in Ioc 0 L,B t i j) := by
  have a := bare_trace_time A B L c
  have b := bare_trace_time A (fun t => (B t)ᵀ) L (fun i j => c j i)
  simp_rw [normal_wick_trace]
  refine ⟨(a.1.add b.1).const_mul _,?_⟩
  rw [integral_const_mul,integral_add a.1 b.1,a.2,b.2]
  rfl

end
end SlabHeat3D
