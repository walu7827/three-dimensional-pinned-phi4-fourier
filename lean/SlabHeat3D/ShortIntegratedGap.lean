import SlabHeat3D.ShortInputRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
local notation "V" => slabVolume n M

theorem short_integral_gap {A D : ℝ → Quad} {L K : ℝ} (p : 0≤L)
    (a : ∀ i j,Continuous (fun t => A t i j)) (d : ∀ i j,Continuous (fun t => D t i j))
    (g : ∀ t ∈ Set.Icc (0:ℝ) L,hsDistance (A t) (D t)≤K) :
    hsDistance (fun i j => ∫ t in Ioc 0 L,A t i j) (fun i j => ∫ t in Ioc 0 L,D t i j)≤L*K := by
  let z : ℂ := ((Real.sqrt V)⁻¹:ℝ)
  have r : ‖z‖=(Real.sqrt V)⁻¹ := by
    rw [show z=((Real.sqrt V)⁻¹:ℝ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  let f := fun t (v : J × J) => z*(A t v.1 v.2-D t v.1 v.2)
  have i (v : J × J) : IntegrableOn (fun t => f t v) (Ioc 0 L) :=
    ((a _ _).sub (d _ _)).integrableOn_Ioc.const_mul z
  have b : ∀ᵐ t ∂volume.restrict (Ioc 0 L),cLength (f t)≤K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    unfold f
    rw [length_mul,r]
    exact (hs_distance_formula (A t) (D t)).symm.le.trans (g t ⟨h.1.le,h.2⟩)
  have w := length_integral_le i (integrable_const K) b
  have e (v : J × J) : (∫ t in Ioc 0 L,f t v)=
      z*((∫ t in Ioc 0 L,A t v.1 v.2)-(∫ t in Ioc 0 L,D t v.1 v.2)) := by
    unfold f
    rw [integral_const_mul,integral_sub (a _ _).integrableOn_Ioc (d _ _).integrableOn_Ioc]
  simp_rw [e] at w
  rw [length_mul,r,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left p,smul_eq_mul] at w
  rw [hs_distance_formula]
  exact w

end
end SlabHeat3D
